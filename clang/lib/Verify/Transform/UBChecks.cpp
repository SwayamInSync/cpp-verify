//===--- UBChecks.cpp - valid(p, n) extent obligations --------------------===//
#include "UBChecks.h"
#include "../IR/VExpr.h"
#include "Origins.h"
#include "SpecInline.h"
#include "SubobjectBounds.h"
#include "llvm/ADT/STLExtras.h"
#include <map>
#include <set>

using namespace clang;
using namespace verify;

namespace {

bool isInteger(const VType &T) {
  return T.Kind == VTypeKind::Int32 || T.Kind == VTypeKind::Int64;
}

bool sameIntegerRepresentation(const VType &L, const VType &R) {
  return L.Kind == R.Kind && L.IntMode == R.IntMode &&
         L.IsSigned == R.IsSigned && L.BitWidth == R.BitWidth;
}

VType mathOffsetType() { return VType::makeInt(VIntMode::Math, 64, true); }

std::unique_ptr<VExpr> mathValue(const VExpr *E) {
  if (!E)
    return nullptr;
  VType MathTy = E->Ty;
  MathTy.IntMode = VIntMode::Math;
  if (E->Ty.IntMode == VIntMode::Math)
    return cloneVExpr(E);
  return std::make_unique<VCastExpr>(cloneVExpr(E), E->Ty, MathTy, E->Loc);
}

const VExpr *machineValueInsideMathCast(const VExpr *E) {
  if (!E || E->K != VExpr::Cast)
    return nullptr;
  const auto *Cast = static_cast<const VCastExpr *>(E);
  if (Cast->FromTy.IntMode != VIntMode::Machine ||
      Cast->Ty.IntMode != VIntMode::Math)
    return nullptr;
  return Cast->Inner.get();
}

std::unique_ptr<VExpr> unscalePointerOffset(const VExpr *E,
                                            uint64_t PointeeSize) {
  if (!E || PointeeSize == 0)
    return nullptr;
  if (PointeeSize == 1) {
    if (const VExpr *Machine = machineValueInsideMathCast(E))
      return cloneVExpr(Machine);
    return cloneVExpr(E);
  }
  if (E->K != VExpr::BinOp)
    return nullptr;
  const auto *Mul = static_cast<const VBinOpExpr *>(E);
  if (Mul->Op != VBinOp::Mul)
    return nullptr;
  auto IsStride = [PointeeSize](const VExpr *Candidate) {
    return Candidate && Candidate->K == VExpr::Literal &&
           static_cast<const VLiteralExpr *>(Candidate)->Value ==
               std::to_string(PointeeSize);
  };
  if (IsStride(Mul->Rhs.get()))
    if (const VExpr *Machine = machineValueInsideMathCast(Mul->Lhs.get()))
      return cloneVExpr(Machine);
  if (IsStride(Mul->Lhs.get()))
    if (const VExpr *Machine = machineValueInsideMathCast(Mul->Rhs.get()))
      return cloneVExpr(Machine);
  return nullptr;
}

bool isPointerBase(const VExpr *E, const std::string &Base) {
  while (E && E->K == VExpr::Cast)
    E = static_cast<const VCastExpr *>(E)->Inner.get();
  return E && E->K == VExpr::Var &&
         static_cast<const VVarExpr *>(E)->Name == Base;
}

const VExpr *directPointerVariable(const VExpr *E) {
  while (E && E->K == VExpr::Cast)
    E = static_cast<const VCastExpr *>(E)->Inner.get();
  return E && E->K == VExpr::Var && E->Ty.Kind == VTypeKind::Ptr ? E : nullptr;
}

bool containsValidCall(const VExpr *E) {
  if (!E)
    return false;
  switch (E->K) {
  case VExpr::Literal:
  case VExpr::Var:
  case VExpr::Result:
    return false;
  case VExpr::BinOp: {
    const auto *B = static_cast<const VBinOpExpr *>(E);
    return containsValidCall(B->Lhs.get()) || containsValidCall(B->Rhs.get());
  }
  case VExpr::UnaryOp:
    return containsValidCall(
        static_cast<const VUnaryOpExpr *>(E)->Operand.get());
  case VExpr::Cast:
    return containsValidCall(static_cast<const VCastExpr *>(E)->Inner.get());
  case VExpr::Load:
    return containsValidCall(static_cast<const VLoadExpr *>(E)->Ptr.get());
  case VExpr::Old:
    return containsValidCall(static_cast<const VOldExpr *>(E)->Inner.get());
  case VExpr::Conditional: {
    const auto *C = static_cast<const VConditionalExpr *>(E);
    return containsValidCall(C->Cond.get()) ||
           containsValidCall(C->Then.get()) || containsValidCall(C->Else.get());
  }
  case VExpr::Forall:
  case VExpr::Exists: {
    const auto *Q = static_cast<const VQuantifiedExpr *>(E);
    return containsValidCall(Q->Lo.get()) || containsValidCall(Q->Hi.get()) ||
           containsValidCall(Q->Body.get());
  }
  case VExpr::HeapStore: {
    const auto *S = static_cast<const VHeapStoreExpr *>(E);
    return containsValidCall(S->Ptr.get()) || containsValidCall(S->Val.get());
  }
  case VExpr::HeapFrame:
    return llvm::any_of(static_cast<const VHeapFrameExpr *>(E)->Regions,
                        [](const auto &Region) {
                          return containsValidCall(Region.first.get()) ||
                                 containsValidCall(Region.second.get());
                        });
  case VExpr::FieldAccess:
    return containsValidCall(
        static_cast<const VFieldAccessExpr *>(E)->Base.get());
  case VExpr::SpecCall: {
    const auto *C = static_cast<const VSpecCallExpr *>(E);
    if (C->Callee == "valid")
      return true;
    for (const auto &Arg : C->Args)
      if (containsValidCall(Arg.get()))
        return true;
    return false;
  }
  case VExpr::OverflowCheck: {
    const auto *O = static_cast<const VOverflowCheckExpr *>(E);
    return containsValidCall(O->Lhs.get()) || containsValidCall(O->Rhs.get());
  }
  case VExpr::Require:
    return containsValidCall(static_cast<const VRequireExpr *>(E)->Cond.get());
  }
  return false;
}

std::unique_ptr<VExpr> directElementOffset(const VExpr *Addr,
                                           const std::string &Base,
                                           uint64_t PointeeSize,
                                           const VType &IndexType) {
  while (Addr && Addr->K == VExpr::Cast)
    Addr = static_cast<const VCastExpr *>(Addr)->Inner.get();
  if (isPointerBase(Addr, Base))
    return std::make_unique<VLiteralExpr>(0, IndexType, Addr->Loc);
  if (!Addr || Addr->K != VExpr::BinOp)
    return nullptr;
  const auto *Add = static_cast<const VBinOpExpr *>(Addr);
  if (Add->Op != VBinOp::Add)
    return nullptr;
  if (isPointerBase(Add->Lhs.get(), Base))
    return unscalePointerOffset(Add->Rhs.get(), PointeeSize);
  if (isPointerBase(Add->Rhs.get(), Base))
    return unscalePointerOffset(Add->Lhs.get(), PointeeSize);
  return nullptr;
}

// The base pointer an address is rooted at: strips casts and pointer arithmetic
// (`p + i` -> `p`). Returns a Var when the root is a named pointer.
const VExpr *pointerBase(const VExpr *E) {
  if (!E)
    return nullptr;
  switch (E->K) {
  case VExpr::Cast:
    return pointerBase(static_cast<const VCastExpr *>(E)->Inner.get());
  case VExpr::Load:
    return pointerBase(static_cast<const VLoadExpr *>(E)->Ptr.get());
  case VExpr::BinOp: {
    const auto *B = static_cast<const VBinOpExpr *>(E);
    if (B->Op == VBinOp::Add || B->Op == VBinOp::Sub) {
      if (const VExpr *L = pointerBase(B->Lhs.get()); L && L->K == VExpr::Var)
        return L;
      if (const VExpr *R = pointerBase(B->Rhs.get()); R && R->K == VExpr::Var)
        return R;
    }
    return E;
  }
  default:
    return E;
  }
}

// The target-byte offset of an address relative to its base pointer: bare `p`
// becomes zero and typed pointer steps are already stride-scaled. Returns null
// if Addr is not a base(+/-)offset form rooted at Base.
std::unique_ptr<VExpr> pointerOffset(const VExpr *Addr,
                                     const std::string &Base) {
  if (!Addr)
    return nullptr;
  if (Addr->K == VExpr::Cast)
    return pointerOffset(static_cast<const VCastExpr *>(Addr)->Inner.get(),
                         Base);
  if (Addr->K == VExpr::Var) {
    if (static_cast<const VVarExpr *>(Addr)->Name == Base)
      return std::make_unique<VLiteralExpr>(0, mathOffsetType(), Addr->Loc);
    return nullptr;
  }
  if (Addr->K == VExpr::BinOp) {
    const auto *B = static_cast<const VBinOpExpr *>(Addr);
    if (B->Op == VBinOp::Add || B->Op == VBinOp::Sub) {
      if (auto LO = pointerOffset(B->Lhs.get(), Base)) {
        // A field's byte offset is a pointer-typed literal.
        std::unique_ptr<VExpr> RO;
        if (B->Rhs->Ty.Kind != VTypeKind::Ptr)
          RO = cloneVExpr(B->Rhs.get());
        else if (B->Rhs->K == VExpr::Literal)
          RO = std::make_unique<VLiteralExpr>(
              static_cast<const VLiteralExpr *>(B->Rhs.get())->Value,
              mathOffsetType(), B->Rhs->Loc);
        else
          return nullptr;
        return std::make_unique<VBinOpExpr>(B->Op, std::move(LO),
                                            std::move(RO), mathOffsetType(),
                                            B->Loc);
      }
      if (B->Op == VBinOp::Add)
        if (auto RO = pointerOffset(B->Rhs.get(), Base))
          return std::make_unique<VBinOpExpr>(
              VBinOp::Add, cloneVExpr(B->Lhs.get()), std::move(RO),
              mathOffsetType(), B->Loc);
    }
  }
  return nullptr;
}

//===----------------------------------------------------------------------===//
// The checker. Holds the declared buffer lengths (from `valid(p, n)`
// preconditions) so array accesses get bounds obligations, and emits the
// arithmetic obligations (overflow, division). See docs/UB-CHECKING.md.
//===----------------------------------------------------------------------===//
struct UBInstrumenter {
  // The functions of the program, to find the condition of a choice.
  const std::map<std::string, const VFunction *> *Functions = nullptr;
  // base pointer name -> its declared length (from `valid(p, n)`).
  std::map<std::string, const VExpr *> ValidLen;
  std::map<std::string, uint64_t> ValidPointeeSize;
  std::optional<std::string> Error;
  // The parameters' objects, when an access through a pointer without
  // provenance must lie in one of them.
  bool ObjectModel = false;
  std::vector<AbstractObject> Objects;
  // The address of the access being instrumented: its own arithmetic is
  // covered by the access check.
  const VExpr *AccessAddress = nullptr;
  // Parameters the body assigns, whose current value may address another
  // object than their entry value.
  std::set<std::string> Reassigned;
  // Pointers to subobjects, which address only their companions' bytes.
  std::set<std::string> Bounded;
  // An expression outside the body, such as a contract clause: a read under
  // old is checked in the entry state, and a quantifier's body at every
  // value of its range.
  bool InContract = false;

  // Other lies in the closed bounds of Bounded, a pointer into a subobject.
  std::unique_ptr<VExpr> sameSubobject(const VExpr *Bounded,
                                       const VExpr *Other) const {
    if (!ObjectModel)
      return nullptr;
    auto Lo = pointerBound(Bounded, /*Upper=*/false, this->Bounded);
    auto Hi = pointerBound(Bounded, /*Upper=*/true, this->Bounded);
    if (!Lo || !Hi)
      return nullptr;
    const SourceLocation Loc = Other->Loc;
    return std::make_unique<VBinOpExpr>(
        VBinOp::And,
        std::make_unique<VBinOpExpr>(VBinOp::Le, std::move(Lo),
                                     cloneVExpr(Other), VType::makeBool(), Loc),
        std::make_unique<VBinOpExpr>(VBinOp::Le, cloneVExpr(Other),
                                     std::move(Hi), VType::makeBool(), Loc),
        VType::makeBool(), Loc);
  }

  // A pointer to a subobject addresses only the bytes [lo, hi) its bounds
  // name: an access lies there, a step in their closure.
  std::unique_ptr<VExpr> subobjectObligation(const VExpr *Addr,
                                             bool Closed) const {
    if (!ObjectModel || !Addr || Addr->Ty.Kind != VTypeKind::Ptr)
      return nullptr;
    auto Lo = pointerBound(Addr, /*Upper=*/false, Bounded);
    auto Hi = pointerBound(Addr, /*Upper=*/true, Bounded);
    if (!Lo || !Hi)
      return nullptr;
    const SourceLocation Loc = Addr->Loc;
    auto Low = std::make_unique<VBinOpExpr>(
        VBinOp::Le, std::move(Lo), cloneVExpr(Addr), VType::makeBool(), Loc);
    auto High = std::make_unique<VBinOpExpr>(Closed ? VBinOp::Le : VBinOp::Lt,
                                             cloneVExpr(Addr), std::move(Hi),
                                             VType::makeBool(), Loc);
    return std::make_unique<VBinOpExpr>(
        VBinOp::And, std::move(Low), std::move(High), VType::makeBool(), Loc);
  }

  // The object of a parameter that keeps its entry value, when Root is one.
  const AbstractObject *parameterObject(const VExpr *Root) const {
    if (!Root || Root->K != VExpr::Var)
      return nullptr;
    const std::string &Name = static_cast<const VVarExpr *>(Root)->Name;
    if (Reassigned.count(Name))
      return nullptr;
    for (const AbstractObject &Object : Objects)
      if (Object.Name == Name)
        return &Object;
    return nullptr;
  }

  // A global variable's fixed address: its cell is always accessible.
  static bool isGlobalCell(const VExpr *Root) {
    return Root->K == VExpr::Literal && Root->Ty.Kind == VTypeKind::Ptr &&
           static_cast<const VLiteralExpr *>(Root)->Value != "0";
  }

  static std::unique_ptr<VExpr> entryValue(const VExpr *E) {
    return std::make_unique<VOldExpr>(cloneVExpr(E), E->Ty, E->Loc);
  }

  // Every address lies in [Root, Root + sizeof(*Root)), or its closure, when
  // Root is a valid object of its own: a callee's result or a foreign object.
  static std::unique_ptr<VExpr>
  validSingleObject(const VExpr *Root, const std::vector<const VExpr *> &Within,
                    bool Closed, SourceLocation Loc) {
    const uint64_t Size = Root->Ty.PointeeSizeBytes;
    if (Size == 0)
      return std::make_unique<VLiteralExpr>(false, VType::makeBool(), Loc);
    std::unique_ptr<VExpr> Result = std::make_unique<VBinOpExpr>(
        VBinOp::And,
        std::make_unique<VBinOpExpr>(
            VBinOp::Ne, cloneVExpr(Root),
            std::make_unique<VLiteralExpr>(0, VType::makePtr(), Loc),
            VType::makeBool(), Loc),
        std::make_unique<VUnaryOpExpr>(VUnaryOp::ValidPtr, cloneVExpr(Root),
                                       VType::makeBool(), Loc),
        VType::makeBool(), Loc);
    for (const VExpr *Address : Within) {
      auto End = std::make_unique<VBinOpExpr>(
          VBinOp::Add, cloneVExpr(Root),
          std::make_unique<VLiteralExpr>(std::to_string(Size),
                                         mathOffsetType(), Loc),
          Root->Ty, Loc);
      auto Low = std::make_unique<VBinOpExpr>(VBinOp::Le, cloneVExpr(Root),
                                              cloneVExpr(Address),
                                              VType::makeBool(), Loc);
      auto High = std::make_unique<VBinOpExpr>(
          Closed ? VBinOp::Le : VBinOp::Lt, cloneVExpr(Address), std::move(End),
          VType::makeBool(), Loc);
      Result = std::make_unique<VBinOpExpr>(
          VBinOp::And, std::move(Result),
          std::make_unique<VBinOpExpr>(VBinOp::And, std::move(Low),
                                       std::move(High), VType::makeBool(), Loc),
          VType::makeBool(), Loc);
    }
    return Result;
  }

  // Addresses lie in a global's object of Size bytes at Address.
  static std::unique_ptr<VExpr>
  globalMembership(const std::string &Origin, const VType &PointerType,
                   const std::vector<const VExpr *> &Within, bool Closed,
                   SourceLocation Loc) {
    auto [Address, Size] = globalOriginExtent(Origin);
    std::unique_ptr<VExpr> All =
        std::make_unique<VLiteralExpr>(true, VType::makeBool(), Loc);
    for (const VExpr *At : Within) {
      auto Start = std::make_unique<VLiteralExpr>(Address, PointerType, Loc);
      auto End = std::make_unique<VBinOpExpr>(
          VBinOp::Add, cloneVExpr(Start.get()),
          std::make_unique<VLiteralExpr>(std::to_string(Size), mathOffsetType(),
                                         Loc),
          PointerType, Loc);
      auto Low = std::make_unique<VBinOpExpr>(
          VBinOp::Le, std::move(Start), cloneVExpr(At), VType::makeBool(), Loc);
      auto High = std::make_unique<VBinOpExpr>(Closed ? VBinOp::Le : VBinOp::Lt,
                                               cloneVExpr(At), std::move(End),
                                               VType::makeBool(), Loc);
      All = std::make_unique<VBinOpExpr>(
          VBinOp::And, std::move(All),
          std::make_unique<VBinOpExpr>(VBinOp::And, std::move(Low),
                                       std::move(High), VType::makeBool(), Loc),
          VType::makeBool(), Loc);
    }
    return All;
  }

  // Addresses lie in one object they may address: the one their origin
  // names when it is known, else their parameter's when they step from one,
  // otherwise any parameter's or their root's own.
  std::unique_ptr<VExpr> sameObject(const VExpr *Root,
                                    const std::vector<const VExpr *> &Within,
                                    bool Closed, SourceLocation Loc) const {
    auto inObject = [&](const AbstractObject &Object) {
      std::vector<AbstractObject> One{Object};
      std::unique_ptr<VExpr> All;
      for (const VExpr *Address : Within) {
        auto Member = objectMembership(One, Address, Closed, Loc, entryValue);
        All = All ? std::make_unique<VBinOpExpr>(VBinOp::And, std::move(All),
                                                 std::move(Member),
                                                 VType::makeBool(), Loc)
                  : std::move(Member);
      }
      return All;
    };
    // A pointer whose origins are known stays in the object it came from.
    if (auto Origins = pointerOrigins(Root)) {
      auto Term = Origins->size() > 1 ? pointerOriginTerm(Root) : nullptr;
      std::unique_ptr<VExpr> Any =
          std::make_unique<VLiteralExpr>(false, VType::makeBool(), Loc);
      for (const std::string &Origin : *Origins) {
        std::unique_ptr<VExpr> In;
        if (isGlobalOrigin(Origin)) {
          In = globalMembership(Origin, Root->Ty, Within, Closed, Loc);
        } else {
          auto Object = llvm::find_if(Objects, [&](const AbstractObject &O) {
            return O.Name == Origin;
          });
          if (Object == Objects.end())
            continue;
          In = inObject(*Object);
        }
        if (Term)
          In = std::make_unique<VBinOpExpr>(
              VBinOp::And,
              std::make_unique<VBinOpExpr>(VBinOp::Eq, cloneVExpr(Term.get()),
                                           originIdentity(Origin, Loc),
                                           VType::makeBool(), Loc),
              std::move(In), VType::makeBool(), Loc);
        Any = std::make_unique<VBinOpExpr>(
            VBinOp::Or, std::move(Any), std::move(In), VType::makeBool(), Loc);
      }
      if (!Origins->empty() && (Origins->size() == 1 || Term))
        return Any;
    }
    if (const AbstractObject *Object = parameterObject(Root))
      return inObject(*Object);
    std::unique_ptr<VExpr> Any = validSingleObject(Root, Within, Closed, Loc);
    for (const AbstractObject &Object : Objects)
      Any = std::make_unique<VBinOpExpr>(VBinOp::Or, std::move(Any),
                                         inObject(Object), VType::makeBool(),
                                         Loc);
    return Any;
  }

  // An access at Addr lies in an object it may address. A null base is the
  // dereference check's to report.
  std::unique_ptr<VExpr> accessObligation(const VExpr *Addr) const {
    if (!ObjectModel || !Addr || Addr->Ty.Kind != VTypeKind::Ptr ||
        hasRepresentedRoot(Addr))
      return nullptr;
    const VExpr *Root = addressRoot(Addr);
    if (!Root || isGlobalCell(Root))
      return nullptr;
    auto NullBase = std::make_unique<VBinOpExpr>(
        VBinOp::Eq, cloneVExpr(Root),
        std::make_unique<VLiteralExpr>(0, VType::makePtr(), Addr->Loc),
        VType::makeBool(), Addr->Loc);
    return std::make_unique<VBinOpExpr>(
        VBinOp::Or, std::move(NullBase),
        sameObject(Root, {Addr}, /*Closed=*/false, Addr->Loc),
        VType::makeBool(), Addr->Loc);
  }

  // Pointer arithmetic stays within its operand's object, one past its end
  // included.
  std::unique_ptr<VExpr> arithmeticObligation(const VBinOpExpr *B) const {
    if (!ObjectModel || B->Ty.Kind != VTypeKind::Ptr ||
        (B->Op != VBinOp::Add && B->Op != VBinOp::Sub) ||
        hasRepresentedRoot(B))
      return nullptr;
    // Exactly one pointer operand: a difference of two pointers is not a
    // step.
    const bool LeftPointer = B->Lhs->Ty.Kind == VTypeKind::Ptr;
    const bool RightPointer = B->Rhs->Ty.Kind == VTypeKind::Ptr;
    if (LeftPointer == RightPointer)
      return nullptr;
    const VExpr *Operand = LeftPointer ? B->Lhs.get() : B->Rhs.get();
    const VExpr *Root = addressRoot(Operand);
    if (!Root || isGlobalCell(Root))
      return nullptr;
    const SourceLocation Loc = B->Loc;
    auto Unmoved = std::make_unique<VBinOpExpr>(
        VBinOp::Eq, cloneVExpr(B), cloneVExpr(Operand), VType::makeBool(), Loc);
    return std::make_unique<VBinOpExpr>(
        VBinOp::Or, std::move(Unmoved),
        sameObject(Root, {Operand, B}, /*Closed=*/true, Loc),
        VType::makeBool(), Loc);
  }

  // A pair with a declared extent is separated over its extents
  // (appendExtentSeparation), not over one object each: where the extent is
  // empty its pointer reaches nothing, so the one-object separation said
  // only that p's first element, which no access reads, lies elsewhere, and
  // a caller with an empty extent (n == 0) into another object failed it.
  void dropSingleObjectSeparation(VFunction &Fn) const {
    auto IsNullTest = [](const VExpr *E, std::string &Name) {
      if (!E || E->K != VExpr::BinOp)
        return false;
      const auto *Eq = static_cast<const VBinOpExpr *>(E);
      if (Eq->Op != VBinOp::Eq || Eq->Lhs->K != VExpr::Var)
        return false;
      Name = static_cast<const VVarExpr *>(Eq->Lhs.get())->Name;
      return true;
    };
    auto PairOf = [&](const VExpr *Pre)
        -> std::optional<std::pair<std::string, std::string>> {
      if (Pre->K != VExpr::BinOp ||
          static_cast<const VBinOpExpr *>(Pre)->Op != VBinOp::Or)
        return std::nullopt;
      const VExpr *Nulls = static_cast<const VBinOpExpr *>(Pre)->Lhs.get();
      if (Nulls->K != VExpr::BinOp ||
          static_cast<const VBinOpExpr *>(Nulls)->Op != VBinOp::Or)
        return std::nullopt;
      std::string A, B;
      if (!IsNullTest(static_cast<const VBinOpExpr *>(Nulls)->Lhs.get(), A) ||
          !IsNullTest(static_cast<const VBinOpExpr *>(Nulls)->Rhs.get(), B))
        return std::nullopt;
      return std::make_pair(A, B);
    };
    std::vector<std::unique_ptr<VExpr>> Kept;
    std::vector<ProofObligationKind> KeptKinds;
    for (size_t I = 0; I != Fn.Preconditions.size(); ++I) {
      bool Drop = false;
      if (I >= Fn.ExplicitPreconditionCount &&
          preconditionKind(Fn, I) == ProofObligationKind::Aliasing)
        if (auto Pair = PairOf(Fn.Preconditions[I].get()))
          Drop = llvm::any_of(
              Fn.DisjointAddresses, [&](const VDisjointAddresses &D) {
                return ((D.First == Pair->first && D.Second == Pair->second) ||
                        (D.First == Pair->second && D.Second == Pair->first)) &&
                       (ValidLen.count(D.First) || ValidLen.count(D.Second));
              });
      if (Drop)
        continue;
      Kept.push_back(std::move(Fn.Preconditions[I]));
      KeptKinds.push_back(preconditionKind(Fn, I));
    }
    Fn.Preconditions.clear();
    Fn.PreconditionKinds.clear();
    const unsigned Explicit = Fn.ExplicitPreconditionCount;
    for (size_t I = 0; I != Kept.size(); ++I) {
      if (I < Explicit)
        Fn.Preconditions.push_back(std::move(Kept[I]));
      else
        addPrecondition(Fn, std::move(Kept[I]), KeptKinds[I]);
    }
  }

  // A parameter with a declared extent addresses that extent, not a single
  // object: its validity is the extent's to state.
  void dropSingleObjectValidity(VFunction &Fn) const {
    std::vector<std::unique_ptr<VExpr>> Kept;
    std::vector<ProofObligationKind> KeptKinds;
    for (size_t I = 0; I != Fn.Preconditions.size(); ++I) {
      const VExpr *Pre = Fn.Preconditions[I].get();
      const bool Drop =
          preconditionKind(Fn, I) == ProofObligationKind::PointerValidity &&
          I >= Fn.ExplicitPreconditionCount && Pre->K == VExpr::BinOp &&
          static_cast<const VBinOpExpr *>(Pre)->Op == VBinOp::Or &&
          llvm::any_of(ValidLen, [&](const auto &Extent) {
            const VExpr *Null =
                static_cast<const VBinOpExpr *>(Pre)->Lhs.get();
            if (Null->K != VExpr::BinOp)
              return false;
            const auto *Eq = static_cast<const VBinOpExpr *>(Null);
            return Eq->Op == VBinOp::Eq && Eq->Lhs->K == VExpr::Var &&
                   static_cast<const VVarExpr *>(Eq->Lhs.get())->Name ==
                       Extent.first;
          });
      if (Drop)
        continue;
      Kept.push_back(std::move(Fn.Preconditions[I]));
      KeptKinds.push_back(preconditionKind(Fn, I));
    }
    Fn.Preconditions.clear();
    Fn.PreconditionKinds.clear();
    const unsigned Explicit = Fn.ExplicitPreconditionCount;
    for (size_t I = 0; I != Kept.size(); ++I) {
      if (I < Explicit)
        Fn.Preconditions.push_back(std::move(Kept[I]));
      else
        addPrecondition(Fn, std::move(Kept[I]), KeptKinds[I]);
    }
  }

  // A marker is meaningful only as a positive top-level conjunction clause.
  void scanValid(const VExpr *E) {
    if (!E)
      return;
    if (E->K == VExpr::BinOp) {
      const auto *B = static_cast<const VBinOpExpr *>(E);
      if (B->Op == VBinOp::And) {
        scanValid(B->Lhs.get());
        scanValid(B->Rhs.get());
        return;
      }
    }
    if (E->K == VExpr::SpecCall) {
      const auto *C = static_cast<const VSpecCallExpr *>(E);
      if (C->Callee != "valid") {
        if (containsValidCall(E))
          Error =
              "valid marker must be a positive top-level conjunction clause";
        return;
      }
      if (C->Args.size() != 2) {
        Error = "valid marker must have exactly two arguments";
        return;
      }
      const VExpr *Base = directPointerVariable(C->Args[0].get());
      const VType &LengthType = C->Args[1]->Ty;
      if (!Base || !isInteger(LengthType) || Base->Ty.PointeeSizeBytes == 0) {
        Error = "valid marker requires a bare complete-object pointer and an "
                "integer element count";
        return;
      }
      const std::string &Name = static_cast<const VVarExpr *>(Base)->Name;
      if (ValidLen.count(Name)) {
        Error = "multiple valid markers for the same pointer are unsupported";
        return;
      }
      ValidLen[Name] = C->Args[1].get();
      ValidPointeeSize[Name] = Base->Ty.PointeeSizeBytes;
      return;
    }
    if (containsValidCall(E))
      Error = "valid marker must be a positive top-level conjunction clause";
  }

  void appendValidSemantics(VFunction &Fn) const {
    for (const auto &[Base, Length] : ValidLen) {
      SourceLocation Loc = Length->Loc;
      const uint64_t PointeeSize = ValidPointeeSize.at(Base);
      VType PointerType = VType::makePtr(PointeeSize);
      Fn.ValidExtents.emplace_back(Base, PointerType, cloneVExpr(Length));
      auto Pointer = std::make_unique<VVarExpr>(Base, PointerType, Loc);
      auto NonNegative = std::make_unique<VBinOpExpr>(
          VBinOp::Ge, cloneVExpr(Length),
          std::make_unique<VLiteralExpr>(0, Length->Ty, Loc), VType::makeBool(),
          Loc);
      auto Empty = std::make_unique<VBinOpExpr>(
          VBinOp::Eq, cloneVExpr(Length),
          std::make_unique<VLiteralExpr>(0, Length->Ty, Loc), VType::makeBool(),
          Loc);
      auto NonNull = std::make_unique<VBinOpExpr>(
          VBinOp::Ne, cloneVExpr(Pointer.get()),
          std::make_unique<VLiteralExpr>(0, VType::makePtr(), Loc),
          VType::makeBool(), Loc);
      auto IsValid = std::make_unique<VUnaryOpExpr>(
          VUnaryOp::ValidPtr, std::move(Pointer), VType::makeBool(), Loc);
      auto NonEmptyValid = std::make_unique<VBinOpExpr>(
          VBinOp::And, std::move(NonNull), std::move(IsValid),
          VType::makeBool(), Loc);
      auto ValidExtent = std::make_unique<VBinOpExpr>(
          VBinOp::Or, std::move(Empty), std::move(NonEmptyValid),
          VType::makeBool(), Loc);
      addPrecondition(Fn,
                      std::make_unique<VBinOpExpr>(
                          VBinOp::And, std::move(NonNegative),
                          std::move(ValidExtent), VType::makeBool(), Loc),
                      ProofObligationKind::PointerValidity);
    }
  }

  // An extent is its pointer's complete object for the non-aliasing default.
  void appendExtentSeparation(VFunction &Fn) const {
    for (const VDisjointAddresses &Pair : Fn.DisjointAddresses) {
      const auto First = ValidLen.find(Pair.First);
      const auto Second = ValidLen.find(Pair.Second);
      if (First == ValidLen.end() && Second == ValidLen.end())
        continue;
      const SourceLocation Loc =
          (First != ValidLen.end() ? First->second : Second->second)->Loc;
      auto pointer = [&](const std::string &Name) {
        return std::make_unique<VVarExpr>(Name, VType::makePtr(), Loc);
      };
      auto makeOr = [&](std::unique_ptr<VExpr> L, std::unique_ptr<VExpr> R) {
        return std::make_unique<VBinOpExpr>(
            VBinOp::Or, std::move(L), std::move(R), VType::makeBool(), Loc);
      };
      std::unique_ptr<VExpr> Separated;
      auto addCase = [&](std::unique_ptr<VExpr> Case) {
        Separated = Separated ? makeOr(std::move(Separated), std::move(Case))
                              : std::move(Case);
      };
      for (const std::string *Name : {&Pair.First, &Pair.Second})
        addCase(std::make_unique<VBinOpExpr>(
            VBinOp::Eq, pointer(*Name),
            std::make_unique<VLiteralExpr>(0, VType::makePtr(), Loc),
            VType::makeBool(), Loc));
      for (const auto &Extent : {First, Second})
        if (Extent != ValidLen.end())
          addCase(std::make_unique<VBinOpExpr>(
              VBinOp::Eq, cloneVExpr(Extent->second),
              std::make_unique<VLiteralExpr>(0, Extent->second->Ty, Loc),
              VType::makeBool(), Loc));
      auto end = [&](const std::string &Name, uint64_t SizeBytes,
                     decltype(First) Extent) -> std::unique_ptr<VExpr> {
        std::unique_ptr<VExpr> Bytes;
        if (Extent == ValidLen.end()) {
          Bytes = std::make_unique<VLiteralExpr>(std::to_string(SizeBytes),
                                                 VType::makePtr(), Loc);
        } else {
          Bytes = mathValue(Extent->second);
          const uint64_t Stride = ValidPointeeSize.at(Name);
          if (Stride > 1) {
            VType MathTy = Bytes->Ty;
            Bytes = std::make_unique<VBinOpExpr>(
                VBinOp::Mul, std::move(Bytes),
                std::make_unique<VLiteralExpr>(std::to_string(Stride), MathTy,
                                               Loc),
                MathTy, Loc);
          }
        }
        return std::make_unique<VBinOpExpr>(VBinOp::Add, pointer(Name),
                                            std::move(Bytes), VType::makePtr(),
                                            Loc);
      };
      addCase(std::make_unique<VBinOpExpr>(
          VBinOp::Le, end(Pair.First, Pair.FirstSizeBytes, First),
          pointer(Pair.Second), VType::makeBool(), Loc));
      addCase(std::make_unique<VBinOpExpr>(
          VBinOp::Le, end(Pair.Second, Pair.SecondSizeBytes, Second),
          pointer(Pair.First), VType::makeBool(), Loc));
      addPrecondition(Fn, std::move(Separated), ProofObligationKind::Aliasing);
    }
  }

  // Bounds obligation for an access at Addr when the base pointer has a
  // declared element count; null when no extent applies.
  std::unique_ptr<VExpr> boundsObligation(const VExpr *Addr) {
    const VExpr *B = pointerBase(Addr);
    if (!B || B->K != VExpr::Var)
      return nullptr;
    auto It = ValidLen.find(static_cast<const VVarExpr *>(B)->Name);
    if (It == ValidLen.end())
      return nullptr;
    const std::string &Base = static_cast<const VVarExpr *>(B)->Name;
    const auto SizeIt = ValidPointeeSize.find(Base);
    if (SizeIt == ValidPointeeSize.end() || SizeIt->second == 0)
      return std::make_unique<VLiteralExpr>(false, VType::makeBool(),
                                            Addr->Loc);
    const uint64_t PointeeSize = SizeIt->second;
    if (auto ElementOffset =
            directElementOffset(Addr, Base, PointeeSize, It->second->Ty)) {
      if (sameIntegerRepresentation(ElementOffset->Ty, It->second->Ty)) {
        auto Ge = std::make_unique<VBinOpExpr>(
            VBinOp::Ge, cloneVExpr(ElementOffset.get()),
            std::make_unique<VLiteralExpr>(0, ElementOffset->Ty, Addr->Loc),
            VType::makeBool(), Addr->Loc);
        auto Lt = std::make_unique<VBinOpExpr>(
            VBinOp::Lt, std::move(ElementOffset), cloneVExpr(It->second),
            VType::makeBool(), Addr->Loc);
        return std::make_unique<VBinOpExpr>(VBinOp::And, std::move(Ge),
                                            std::move(Lt), VType::makeBool(),
                                            Addr->Loc);
      }
    }
    auto Off = pointerOffset(Addr, static_cast<const VVarExpr *>(B)->Name);
    if (!Off)
      return nullptr;
    SourceLocation Loc = Addr->Loc;
    auto Limit = mathValue(It->second);
    if (!Limit)
      return std::make_unique<VLiteralExpr>(false, VType::makeBool(), Loc);
    if (PointeeSize > 1) {
      VType MathTy = Limit->Ty;
      auto Stride = std::make_unique<VLiteralExpr>(std::to_string(PointeeSize),
                                                   MathTy, Loc);
      Limit = std::make_unique<VBinOpExpr>(VBinOp::Mul, std::move(Limit),
                                           std::move(Stride), MathTy, Loc);
    }
    auto Ge = std::make_unique<VBinOpExpr>(
        VBinOp::Ge, cloneVExpr(Off.get()),
        std::make_unique<VLiteralExpr>(0, mathOffsetType(), Loc),
        VType::makeBool(), Loc);
    auto Lt = std::make_unique<VBinOpExpr>(
        VBinOp::Lt, std::move(Off), std::move(Limit), VType::makeBool(), Loc);
    return std::make_unique<VBinOpExpr>(VBinOp::And, std::move(Ge),
                                        std::move(Lt), VType::makeBool(), Loc);
  }

  static std::unique_ptr<VExpr> evaluationGuard(const VExpr *Parent,
                                                std::unique_ptr<VExpr> Local,
                                                SourceLocation Loc) {
    if (!Parent)
      return Local;
    return std::make_unique<VBinOpExpr>(VBinOp::And, cloneVExpr(Parent),
                                        std::move(Local), VType::makeBool(),
                                        Loc);
  }

  struct UBObligation {
    ProofObligationKind Kind;
    std::unique_ptr<VExpr> Cond;
  };

  static void appendObligation(ProofObligationKind Kind,
                               std::unique_ptr<VExpr> Obligation,
                               const VExpr *Guard,
                               std::vector<UBObligation> &Out) {
    if (Guard) {
      SourceLocation Loc = Obligation->Loc;
      auto NotGuard = std::make_unique<VUnaryOpExpr>(
          VUnaryOp::Not, cloneVExpr(Guard), VType::makeBool(), Loc);
      Obligation = std::make_unique<VBinOpExpr>(VBinOp::Or, std::move(NotGuard),
                                                std::move(Obligation),
                                                VType::makeBool(), Loc);
    }
    Out.push_back({Kind, std::move(Obligation)});
  }

  // Walk E and append safety obligations under the exact C++ evaluation path.
  void collectObligations(const VExpr *E, std::vector<UBObligation> &Out,
                          const VExpr *Guard = nullptr) {
    if (!E)
      return;
    switch (E->K) {
    case VExpr::BinOp: {
      const auto *B = static_cast<const VBinOpExpr *>(E);
      if (E != AccessAddress) {
        if (auto Arithmetic = arithmeticObligation(B))
          appendObligation(ProofObligationKind::Bounds, std::move(Arithmetic),
                           Guard, Out);
        if (auto Within = subobjectObligation(B, /*Closed=*/true))
          appendObligation(ProofObligationKind::Bounds, std::move(Within),
                           Guard, Out);
      }
      // Pointers into a subobject differ only from pointers into the same
      // array ([expr.add]): each lies in the other's bounds.
      if (B->Op == VBinOp::Sub && B->Lhs->Ty.Kind == VTypeKind::Ptr &&
          B->Rhs->Ty.Kind == VTypeKind::Ptr)
        for (auto [Bounded, Other] : {std::pair{B->Lhs.get(), B->Rhs.get()},
                                      std::pair{B->Rhs.get(), B->Lhs.get()}})
          if (auto Within = sameSubobject(Bounded, Other))
            appendObligation(ProofObligationKind::PointerDifference,
                             std::move(Within), Guard, Out);
      collectObligations(B->Lhs.get(), Out, Guard);
      if (B->Op == VBinOp::And || B->Op == VBinOp::Or) {
        std::unique_ptr<VExpr> RhsCondition = cloneVExpr(B->Lhs.get());
        if (B->Op == VBinOp::Or)
          RhsCondition = std::make_unique<VUnaryOpExpr>(
              VUnaryOp::Not, std::move(RhsCondition), VType::makeBool(),
              B->Loc);
        auto RhsGuard = evaluationGuard(Guard, std::move(RhsCondition), B->Loc);
        collectObligations(B->Rhs.get(), Out, RhsGuard.get());
      } else {
        collectObligations(B->Rhs.get(), Out, Guard);
      }
      break;
    }
    case VExpr::UnaryOp:
      collectObligations(static_cast<const VUnaryOpExpr *>(E)->Operand.get(),
                         Out, Guard);
      break;
    case VExpr::Cast:
      collectObligations(static_cast<const VCastExpr *>(E)->Inner.get(), Out,
                         Guard);
      break;
    case VExpr::Conditional: {
      const auto *C = static_cast<const VConditionalExpr *>(E);
      collectObligations(C->Cond.get(), Out, Guard);
      auto ThenGuard =
          evaluationGuard(Guard, cloneVExpr(C->Cond.get()), C->Loc);
      auto NotCondition = std::make_unique<VUnaryOpExpr>(
          VUnaryOp::Not, cloneVExpr(C->Cond.get()), VType::makeBool(), C->Loc);
      auto ElseGuard = evaluationGuard(Guard, std::move(NotCondition), C->Loc);
      collectObligations(C->Then.get(), Out, ThenGuard.get());
      collectObligations(C->Else.get(), Out, ElseGuard.get());
      break;
    }
    case VExpr::Load: {
      // Array-bounds: a read through p[i] / *(p+i) must be in [0, len(p)).
      const auto *L = static_cast<const VLoadExpr *>(E);
      const VExpr *SavedAccess = AccessAddress;
      AccessAddress = L->Ptr.get();
      collectObligations(L->Ptr.get(), Out, Guard);
      AccessAddress = SavedAccess;
      collectObligations(L->AccessCondition.get(), Out, Guard);
      if (auto Bnd = boundsObligation(L->Ptr.get()))
        appendObligation(ProofObligationKind::Bounds, std::move(Bnd), Guard,
                         Out);
      if (auto Access = accessObligation(L->Ptr.get()))
        appendObligation(ProofObligationKind::Bounds, std::move(Access), Guard,
                         Out);
      if (auto Within = subobjectObligation(L->Ptr.get(), /*Closed=*/false))
        appendObligation(ProofObligationKind::Bounds, std::move(Within), Guard,
                         Out);
      break;
    }
    case VExpr::FieldAccess:
      collectObligations(static_cast<const VFieldAccessExpr *>(E)->Base.get(),
                         Out, Guard);
      break;
    case VExpr::Old: {
      const VExpr *Inner = static_cast<const VOldExpr *>(E)->Inner.get();
      if (!InContract) {
        collectObligations(Inner, Out, Guard);
        break;
      }
      std::vector<UBObligation> InEntry;
      collectObligations(Inner, InEntry);
      for (UBObligation &O : InEntry) {
        const SourceLocation Loc = O.Cond->Loc;
        appendObligation(O.Kind,
                         std::make_unique<VOldExpr>(std::move(O.Cond),
                                                    VType::makeBool(), Loc),
                         Guard, Out);
      }
      break;
    }
    case VExpr::Forall:
    case VExpr::Exists: {
      if (!InContract)
        break;
      const auto *Q = static_cast<const VQuantifiedExpr *>(E);
      collectObligations(Q->Lo.get(), Out, Guard);
      collectObligations(Q->Hi.get(), Out, Guard);
      std::vector<UBObligation> InBody;
      collectObligations(Q->Body.get(), InBody);
      for (UBObligation &O : InBody)
        appendObligation(O.Kind,
                         std::make_unique<VForallExpr>(
                             Q->Binder, cloneVExpr(Q->Lo.get()),
                             cloneVExpr(Q->Hi.get()), std::move(O.Cond), Q->Loc,
                             Q->BinderType),
                         Guard, Out);
      break;
    }
    case VExpr::SpecCall: {
      const auto *S = static_cast<const VSpecCallExpr *>(E);
      // A choose or a set comprehension reads what its condition reads at
      // every candidate; its arguments are parts of that condition.
      if (Functions)
        if (auto Choice = Functions->find(S->CalleeIdentity);
            Choice != Functions->end() && Choice->second->IsChoice)
          if (std::unique_ptr<VExpr> Condition =
                  choiceWitness(*Choice->second, *S)) {
            collectObligations(Condition.get(), Out, Guard);
            break;
          }
      for (const auto &A : S->Args)
        collectObligations(A.get(), Out, Guard);
      break;
    }
    default:
      break;
    }
  }

  void emitObsInto(std::vector<std::unique_ptr<VStmt>> &Out, const VExpr *E) {
    std::vector<UBObligation> Obs;
    collectObligations(E, Obs);
    for (auto &O : Obs) {
      SourceLocation L = O.Cond->Loc;
      Out.push_back(
          std::make_unique<VAssertStmt>(std::move(O.Cond), L, O.Kind));
    }
  }

  void instrumentStmts(std::vector<std::unique_ptr<VStmt>> &Stmts) {
    std::vector<std::unique_ptr<VStmt>> New;
    for (auto &S : Stmts) {
      switch (S->K) {
      case VStmt::Assign:
        emitObsInto(New, static_cast<VAssignStmt &>(*S).Value.get());
        break;
      case VStmt::Store: {
        auto &St = static_cast<VStoreStmt &>(*S);
        // Array-bounds for the write target p[j] = ...
        if (auto Bnd = boundsObligation(St.Ptr.get())) {
          SourceLocation L = Bnd->Loc;
          New.push_back(std::make_unique<VAssertStmt>(
              std::move(Bnd), L, ProofObligationKind::Bounds));
        }
        if (auto Access = accessObligation(St.Ptr.get())) {
          SourceLocation L = Access->Loc;
          New.push_back(std::make_unique<VAssertStmt>(
              std::move(Access), L, ProofObligationKind::Bounds));
        }
        if (auto Within = subobjectObligation(St.Ptr.get(), /*Closed=*/false)) {
          SourceLocation L = Within->Loc;
          New.push_back(std::make_unique<VAssertStmt>(
              std::move(Within), L, ProofObligationKind::Bounds));
        }
        const VExpr *SavedAccess = AccessAddress;
        AccessAddress = St.Ptr.get();
        emitObsInto(New, St.Ptr.get());
        AccessAddress = SavedAccess;
        emitObsInto(New, St.Value.get());
        emitObsInto(New, St.AccessCondition.get());
        break;
      }
      case VStmt::Allocate:
        if (const auto &A = static_cast<VAllocateStmt &>(*S); A.Initializer)
          emitObsInto(New, A.Initializer.get());
        break;
      case VStmt::EndLifetime:
        break;
      case VStmt::Free:
        emitObsInto(New, static_cast<VFreeStmt &>(*S).Ptr.get());
        break;
      case VStmt::Return:
        emitObsInto(New, static_cast<VReturnStmt &>(*S).Value.get());
        break;
      case VStmt::If: {
        auto &I = static_cast<VIfStmt &>(*S);
        emitObsInto(New, I.Cond.get());
        instrumentStmts(I.Then);
        instrumentStmts(I.Else);
        break;
      }
      case VStmt::While: {
        auto &W = static_cast<VWhileStmt &>(*S);
        emitObsInto(New, W.Cond.get());
        instrumentStmts(W.Body);
        std::vector<UBObligation> CondObs;
        collectObligations(W.Cond.get(), CondObs);
        for (auto &O : CondObs) {
          SourceLocation L = O.Cond->Loc;
          W.Body.push_back(
              std::make_unique<VAssertStmt>(std::move(O.Cond), L, O.Kind));
        }
        break;
      }
      case VStmt::Call:
        for (const auto &A : static_cast<VCallStmt &>(*S).Args)
          emitObsInto(New, A.get());
        break;
      case VStmt::Seq:
        instrumentStmts(static_cast<VSeqStmt &>(*S).Stmts);
        break;
      default:
        break;
      }
      New.push_back(std::move(S));
    }
    Stmts = std::move(New);
  }
};

} // namespace

const VExpr *verify::addressRoot(const VExpr *Addr) {
  const VExpr *Root = Addr;
  while (Root) {
    if (Root->K == VExpr::Cast) {
      Root = static_cast<const VCastExpr *>(Root)->Inner.get();
      continue;
    }
    if (Root->K == VExpr::BinOp) {
      const auto *B = static_cast<const VBinOpExpr *>(Root);
      if ((B->Op == VBinOp::Add || B->Op == VBinOp::Sub) &&
          B->Lhs->Ty.Kind == VTypeKind::Ptr) {
        Root = B->Lhs.get();
        continue;
      }
      if (B->Op == VBinOp::Add && B->Rhs->Ty.Kind == VTypeKind::Ptr) {
        Root = B->Rhs.get();
        continue;
      }
    }
    break;
  }
  return Root;
}

std::set<std::string>
verify::assignedNames(const std::vector<std::unique_ptr<VStmt>> &Stmts) {
  std::set<std::string> Names;
  std::function<void(const std::vector<std::unique_ptr<VStmt>> &)> Walk =
      [&](const std::vector<std::unique_ptr<VStmt>> &Body) {
        for (const auto &S : Body) {
          switch (S->K) {
          case VStmt::Assign:
            Names.insert(static_cast<const VAssignStmt &>(*S).Target);
            break;
          case VStmt::Call:
            Names.insert(static_cast<const VCallStmt &>(*S).ResultTarget);
            break;
          case VStmt::If:
            Walk(static_cast<const VIfStmt &>(*S).Then);
            Walk(static_cast<const VIfStmt &>(*S).Else);
            break;
          case VStmt::While:
            Walk(static_cast<const VWhileStmt &>(*S).Body);
            break;
          case VStmt::Seq:
            Walk(static_cast<const VSeqStmt &>(*S).Stmts);
            break;
          case VStmt::GhostBlock:
            Walk(static_cast<const VGhostBlockStmt &>(*S).Body);
            break;
          default:
            break;
          }
        }
      };
  Walk(Stmts);
  return Names;
}

std::vector<AbstractObject> verify::abstractObjects(const VFunction &Fn) {
  std::vector<AbstractObject> Objects;
  for (const auto &[Name, Ty] : Fn.Params) {
    if (Ty.Kind != VTypeKind::Ptr || Ty.PointeeSizeBytes == 0)
      continue;
    AbstractObject Object{Name, Ty, nullptr};
    for (const VValidExtent &Extent : Fn.ValidExtents)
      if (Extent.Base == Name)
        Object.Length = Extent.Length.get();
    Objects.push_back(std::move(Object));
  }
  return Objects;
}

std::unique_ptr<VExpr> verify::objectMembership(
    const std::vector<AbstractObject> &Objects, const VExpr *Address,
    bool Closed, SourceLocation Loc,
    const std::function<std::unique_ptr<VExpr>(const VExpr *)> &Value) {
  auto makeBin = [&](VBinOp Op, std::unique_ptr<VExpr> L,
                     std::unique_ptr<VExpr> R, VType Ty) {
    return std::make_unique<VBinOpExpr>(Op, std::move(L), std::move(R), Ty,
                                        Loc);
  };
  std::unique_ptr<VExpr> Any =
      std::make_unique<VLiteralExpr>(false, VType::makeBool(), Loc);
  for (const AbstractObject &Object : Objects) {
    const uint64_t Stride = Object.PointerType.PointeeSizeBytes;
    VVarExpr Parameter(Object.Name, Object.PointerType, Loc);
    std::unique_ptr<VExpr> Start = Value(&Parameter);
    std::unique_ptr<VExpr> Bytes;
    if (Object.Length) {
      Bytes = mathValue(Value(Object.Length).get());
      if (Stride > 1) {
        const VType Ty = Bytes->Ty;
        Bytes = makeBin(
            VBinOp::Mul, std::move(Bytes),
            std::make_unique<VLiteralExpr>(std::to_string(Stride), Ty, Loc),
            Ty);
      }
    } else {
      Bytes = std::make_unique<VLiteralExpr>(std::to_string(Stride),
                                             mathOffsetType(), Loc);
    }
    auto End = makeBin(VBinOp::Add, cloneVExpr(Start.get()), std::move(Bytes),
                       Object.PointerType);
    auto NonNull = makeBin(
        VBinOp::Ne, cloneVExpr(Start.get()),
        std::make_unique<VLiteralExpr>(0, VType::makePtr(), Loc),
        VType::makeBool());
    auto Low = makeBin(VBinOp::Le, std::move(Start), cloneVExpr(Address),
                       VType::makeBool());
    auto High = makeBin(Closed ? VBinOp::Le : VBinOp::Lt, cloneVExpr(Address),
                        std::move(End), VType::makeBool());
    Any = makeBin(VBinOp::Or, std::move(Any),
                  makeBin(VBinOp::And, std::move(NonNull),
                          makeBin(VBinOp::And, std::move(Low), std::move(High),
                                  VType::makeBool()),
                          VType::makeBool()),
                  VType::makeBool());
  }
  return Any;
}

std::unique_ptr<VExpr> verify::objectPlacement(const AbstractObject &Object,
                                               SourceLocation Loc) {
  auto Start = std::make_unique<VVarExpr>(Object.Name, Object.PointerType, Loc);
  const uint64_t Stride = Object.PointerType.PointeeSizeBytes;
  std::unique_ptr<VExpr> Bytes;
  if (Object.Length) {
    Bytes = mathValue(Object.Length);
    if (Stride > 1)
      Bytes = std::make_unique<VBinOpExpr>(
          VBinOp::Mul, std::move(Bytes),
          std::make_unique<VLiteralExpr>(std::to_string(Stride), Bytes->Ty,
                                         Loc),
          Bytes->Ty, Loc);
  } else {
    Bytes = std::make_unique<VLiteralExpr>(std::to_string(Stride),
                                           mathOffsetType(), Loc);
  }
  auto End = std::make_unique<VBinOpExpr>(VBinOp::Add, cloneVExpr(Start.get()),
                                          std::move(Bytes), Object.PointerType,
                                          Loc);
  auto Null = std::make_unique<VBinOpExpr>(
      VBinOp::Eq, cloneVExpr(Start.get()),
      std::make_unique<VLiteralExpr>(0, VType::makePtr(), Loc),
      VType::makeBool(), Loc);
  auto Positive = std::make_unique<VBinOpExpr>(
      VBinOp::Lt, std::make_unique<VLiteralExpr>(0, VType::makePtr(), Loc),
      std::move(Start), VType::makeBool(), Loc);
  auto Within = std::make_unique<VBinOpExpr>(
      VBinOp::Le, std::move(End),
      std::make_unique<VLiteralExpr>(std::to_string(GlobalRegionBase),
                                     VType::makePtr(), Loc),
      VType::makeBool(), Loc);
  return std::make_unique<VBinOpExpr>(
      VBinOp::Or, std::move(Null),
      std::make_unique<VBinOpExpr>(VBinOp::And, std::move(Positive),
                                   std::move(Within), VType::makeBool(), Loc),
      VType::makeBool(), Loc);
}

bool verify::hasRepresentedRoot(const VExpr *E) {
  if (!E)
    return false;
  switch (E->K) {
  case VExpr::Var:
    return !static_cast<const VVarExpr *>(E)->ProvenanceVariable.empty();
  case VExpr::Cast:
    return hasRepresentedRoot(static_cast<const VCastExpr *>(E)->Inner.get());
  case VExpr::BinOp: {
    const auto *B = static_cast<const VBinOpExpr *>(E);
    if (B->Op != VBinOp::Add && B->Op != VBinOp::Sub)
      return false;
    return (B->Lhs->Ty.Kind == VTypeKind::Ptr &&
            hasRepresentedRoot(B->Lhs.get())) ||
           (B->Rhs->Ty.Kind == VTypeKind::Ptr &&
            hasRepresentedRoot(B->Rhs.get()));
  }
  case VExpr::Conditional: {
    const auto *C = static_cast<const VConditionalExpr *>(E);
    return hasRepresentedRoot(C->Then.get()) ||
           hasRepresentedRoot(C->Else.get());
  }
  default:
    return false;
  }
}

bool verify::usesValidMarker(const VFunction &Fn) {
  for (const auto &Pre : Fn.Preconditions)
    if (containsValidCall(Pre.get()))
      return true;
  return misplacedValidMarker(Fn).has_value();
}

namespace {
/// Finds the first valid(p, n) outside the preconditions, where it would be a
/// spec whose body is `true`.
struct MisplacedValidFinder {
  const char *Where = nullptr;

  void expr(const VExpr *E, const char *Position) {
    if (!Where && containsValidCall(E))
      Where = Position;
  }

  void stmts(const std::vector<std::unique_ptr<VStmt>> &Stmts, bool Ghost) {
    for (const auto &S : Stmts) {
      const char *Code = Ghost ? "ghost code" : "a function body";
      switch (S->K) {
      case VStmt::Assign:
        expr(static_cast<const VAssignStmt &>(*S).Value.get(), Code);
        break;
      case VStmt::Store: {
        const auto &St = static_cast<const VStoreStmt &>(*S);
        expr(St.Ptr.get(), Code);
        expr(St.Value.get(), Code);
        break;
      }
      case VStmt::If: {
        const auto &I = static_cast<const VIfStmt &>(*S);
        expr(I.Cond.get(), Code);
        stmts(I.Then, Ghost);
        stmts(I.Else, Ghost);
        break;
      }
      case VStmt::Assert:
        expr(static_cast<const VAssertStmt &>(*S).Cond.get(),
             "a cppverify::check");
        break;
      case VStmt::Assume:
        expr(static_cast<const VAssumeStmt &>(*S).Cond.get(), Code);
        break;
      case VStmt::ContractAssert:
        expr(static_cast<const VContractAssertStmt &>(*S).Cond.get(),
             "a cppverify::check");
        break;
      case VStmt::Return:
        expr(static_cast<const VReturnStmt &>(*S).Value.get(), Code);
        break;
      case VStmt::While: {
        const auto &W = static_cast<const VWhileStmt &>(*S);
        expr(W.Cond.get(), Code);
        for (const auto &Inv : W.Invariants)
          expr(Inv.get(), "a loop invariant");
        for (const auto &Dec : W.Decreases)
          expr(Dec.get(), "a cppverify::decreases");
        for (const VFootprint &F : W.Modifies) {
          expr(F.Target.get(), "a cppverify::modifies");
          expr(F.Count.get(), "a cppverify::modifies");
        }
        stmts(W.Body, Ghost);
        break;
      }
      case VStmt::Call:
        for (const auto &Arg : static_cast<const VCallStmt &>(*S).Args)
          expr(Arg.get(), Code);
        break;
      case VStmt::Seq:
        stmts(static_cast<const VSeqStmt &>(*S).Stmts, Ghost);
        break;
      case VStmt::GhostBlock:
        stmts(static_cast<const VGhostBlockStmt &>(*S).Body, true);
        break;
      default:
        break;
      }
    }
  }

  void function(const VFunction &Fn) {
    for (const auto &Post : Fn.Postconditions)
      expr(Post.get(), "a postcondition");
    for (const auto &Rec : Fn.Recommends)
      expr(Rec.get(), "a cppverify::recommends");
    for (const auto &Dec : Fn.Decreases)
      expr(Dec.get(), "a cppverify::decreases");
    expr(Fn.Domain.get(), "a cppverify::when");
    for (const VFunction::ClauseProof &Proof : Fn.ClauseProofs)
      stmts(Proof.Body, true);
    stmts(Fn.Body, Fn.IsSpec || Fn.IsProof);
    if (Fn.IsSpec && Where)
      Where = "a spec function";
  }
};
} // namespace

std::optional<std::string> verify::misplacedValidMarker(const VFunction &Fn) {
  MisplacedValidFinder Finder;
  Finder.function(Fn);
  if (!Finder.Where)
    return std::nullopt;
  return std::string("valid(p, n) declares an extent only as a top-level "
                     "condition of a cppverify::pre, and has no meaning in ") +
         Finder.Where;
}

// The memory checks of a contract expression of Fn: against the objects in
// the object model, where an extent is its pointer's object, and against the
// declared extents for a proof function, which is outside it. In a pre- or
// postcondition (Clause) every parameter is its value at entry.
using ProgramFunctions = std::map<std::string, const VFunction *>;

static std::vector<VMemoryCheck> contractChecks(const ProgramFunctions *Functions,
                                                const VFunction &Fn,
                                                const VExpr *E, bool Clause) {
  std::vector<VMemoryCheck> Out;
  if (!E)
    return Out;
  UBInstrumenter UB;
  UB.Functions = Functions;
  if (Fn.ObjectModel) {
    UB.ObjectModel = true;
    UB.Objects = abstractObjects(Fn);
    if (!Clause)
      UB.Reassigned = assignedNames(Fn.Body);
    UB.Bounded = Fn.BoundedPointers;
  } else {
    for (const VValidExtent &Extent : Fn.ValidExtents) {
      UB.ValidLen[Extent.Base] = Extent.Length.get();
      UB.ValidPointeeSize[Extent.Base] = Extent.PointerType.PointeeSizeBytes;
    }
  }
  UB.InContract = true;
  std::vector<UBInstrumenter::UBObligation> Obligations;
  UB.collectObligations(E, Obligations);
  for (auto &O : Obligations)
    Out.push_back({O.Kind, std::move(O.Cond)});
  return Out;
}

// Records beside each loop invariant and cppverify::check in Stmts its
// memory checks.
static void recordContractChecks(const ProgramFunctions *Functions,
                                 const VFunction &Fn,
                                 std::vector<std::unique_ptr<VStmt>> &Stmts) {
  for (auto &S : Stmts)
    switch (S->K) {
    case VStmt::ContractAssert: {
      auto &A = static_cast<VContractAssertStmt &>(*S);
      A.MemoryChecks = contractChecks(Functions, Fn, A.Cond.get(), /*Clause=*/false);
      break;
    }
    case VStmt::If: {
      auto &I = static_cast<VIfStmt &>(*S);
      recordContractChecks(Functions, Fn, I.Then);
      recordContractChecks(Functions, Fn, I.Else);
      break;
    }
    case VStmt::While: {
      auto &W = static_cast<VWhileStmt &>(*S);
      W.InvariantChecks.clear();
      for (const auto &Invariant : W.Invariants)
        W.InvariantChecks.push_back(
            contractChecks(Functions, Fn, Invariant.get(), /*Clause=*/false));
      recordContractChecks(Functions, Fn, W.Body);
      break;
    }
    case VStmt::Seq:
      recordContractChecks(Functions, Fn, static_cast<VSeqStmt &>(*S).Stmts);
      break;
    case VStmt::GhostBlock:
      recordContractChecks(Functions, Fn, static_cast<VGhostBlockStmt &>(*S).Body);
      break;
    default:
      break;
    }
}

std::optional<std::string> verify::instrumentUBChecks(
    VFunction &Fn, const std::map<std::string, const VFunction *> *Functions) {
  if (Fn.IsSpec)
    return std::nullopt;
  UBInstrumenter UB;
  UB.Functions = Functions;
  for (const auto &Pre : Fn.Preconditions)
    UB.scanValid(Pre.get());
  if (UB.Error)
    return UB.Error;
  if (auto Misplaced = misplacedValidMarker(Fn))
    return Misplaced;
  UB.appendValidSemantics(Fn);
  UB.dropSingleObjectSeparation(Fn);
  UB.appendExtentSeparation(Fn);
  if (!Fn.IsProof) {
    Fn.ObjectModel = true;
    UB.ObjectModel = true;
    UB.Objects = abstractObjects(Fn);
    UB.Reassigned = assignedNames(Fn.Body);
    UB.Bounded = Fn.BoundedPointers;
    UB.dropSingleObjectValidity(Fn);
  }
  // Contract expressions are checked as written, before spec inlining.
  Fn.PreconditionChecks.clear();
  for (unsigned I = 0;
       I < Fn.ExplicitPreconditionCount && I < Fn.Preconditions.size(); ++I)
    Fn.PreconditionChecks.push_back(
        contractChecks(Functions, Fn, Fn.Preconditions[I].get(), /*Clause=*/true));
  Fn.PostconditionChecks.clear();
  for (const auto &Post : Fn.Postconditions)
    Fn.PostconditionChecks.push_back(
        contractChecks(Functions, Fn, Post.get(), /*Clause=*/true));
  recordContractChecks(Functions, Fn, Fn.Body);
  UB.instrumentStmts(Fn.Body);
  return std::nullopt;
}
