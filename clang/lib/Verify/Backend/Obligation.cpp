//===--- Obligation.cpp ---------------------------------------------------===//
#include "LogicTerms.h"
#include "ObligationLowering.h"
#include "ObligationSimplify.h"
#include "SpecAxioms.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/MathExtras.h"
#include <algorithm>
#include <tuple>

using namespace clang;
using namespace verify;

LogicSort LogicSort::boolSort() {
  return {LogicSortKind::Bool, 0, LogicSignedness::None};
}

LogicSort LogicSort::mathematicalInteger(unsigned BitWidth, bool IsSigned) {
  return {LogicSortKind::MathematicalInteger, BitWidth,
          IsSigned ? LogicSignedness::Signed : LogicSignedness::Unsigned};
}

LogicSort LogicSort::bitVector(unsigned BitWidth, bool IsSigned) {
  return {LogicSortKind::BitVector, BitWidth,
          IsSigned ? LogicSignedness::Signed : LogicSignedness::Unsigned};
}

LogicSort LogicSort::pointer() {
  return {LogicSortKind::Pointer, 0, LogicSignedness::Unsigned};
}

LogicSort LogicSort::heap() {
  return {LogicSortKind::Heap, 0, LogicSignedness::None};
}

LogicSort LogicSort::collection(LogicSortKind Kind) {
  return {Kind, 0, LogicSignedness::None};
}

bool verify::isCollectionRead(const LogicExpr &E) {
  if (E.K != LogicExpr::Collection)
    return false;
  switch (E.CollectionOp) {
  case LogicCollectionOp::SeqIndex:
  case LogicCollectionOp::SetContains:
  case LogicCollectionOp::MultisetCount:
  case LogicCollectionOp::MapContains:
  case LogicCollectionOp::MapGet:
    return true;
  default:
    return false;
  }
}

const char *verify::logicCollectionOpName(LogicCollectionOp Op) {
  switch (Op) {
  case LogicCollectionOp::SeqEmpty:
    return "seq.empty";
  case LogicCollectionOp::SeqUnit:
    return "seq.unit";
  case LogicCollectionOp::SeqLength:
    return "seq.len";
  case LogicCollectionOp::SeqIndex:
    return "seq.index";
  case LogicCollectionOp::SeqPush:
    return "seq.push";
  case LogicCollectionOp::SeqSubrange:
    return "seq.subrange";
  case LogicCollectionOp::SeqConcat:
    return "seq.concat";
  case LogicCollectionOp::SeqContains:
    return "seq.contains";
  case LogicCollectionOp::SetEmpty:
    return "set.empty";
  case LogicCollectionOp::SetInsert:
    return "set.insert";
  case LogicCollectionOp::SetRemove:
    return "set.remove";
  case LogicCollectionOp::SetContains:
    return "set.contains";
  case LogicCollectionOp::SetUnion:
    return "set.union";
  case LogicCollectionOp::SetIntersect:
    return "set.intersect";
  case LogicCollectionOp::SetDifference:
    return "set.difference";
  case LogicCollectionOp::SetSubset:
    return "set.subset";
  case LogicCollectionOp::MultisetEmpty:
    return "multiset.empty";
  case LogicCollectionOp::MultisetInsert:
    return "multiset.insert";
  case LogicCollectionOp::MultisetRemove:
    return "multiset.remove";
  case LogicCollectionOp::MultisetCount:
    return "multiset.count";
  case LogicCollectionOp::MapEmpty:
    return "map.empty";
  case LogicCollectionOp::MapInsert:
    return "map.insert";
  case LogicCollectionOp::MapRemove:
    return "map.remove";
  case LogicCollectionOp::MapContains:
    return "map.contains";
  case LogicCollectionOp::MapGet:
    return "map.get";
  }
  return "collection";
}

const char *verify::logicSortName(LogicSortKind Kind) {
  switch (Kind) {
  case LogicSortKind::Invalid:
    return "invalid";
  case LogicSortKind::Bool:
    return "bool";
  case LogicSortKind::MathematicalInteger:
    return "int";
  case LogicSortKind::BitVector:
    return "bitvector";
  case LogicSortKind::Pointer:
    return "pointer";
  case LogicSortKind::Heap:
    return "heap";
  case LogicSortKind::Seq:
    return "seq";
  case LogicSortKind::Set:
    return "set";
  case LogicSortKind::Multiset:
    return "multiset";
  case LogicSortKind::Map:
    return "map";
  }
  return "invalid";
}

std::string verify::formatLogicSort(const LogicSort &Sort) {
  switch (Sort.Kind) {
  case LogicSortKind::Invalid:
    return "invalid";
  case LogicSortKind::Bool:
    return "bool";
  case LogicSortKind::MathematicalInteger:
    return std::string(Sort.Signedness == LogicSignedness::Signed ? "math-i"
                                                                  : "math-u") +
           std::to_string(Sort.BitWidth);
  case LogicSortKind::BitVector:
    return std::string(Sort.Signedness == LogicSignedness::Signed ? "i" : "u") +
           std::to_string(Sort.BitWidth);
  case LogicSortKind::Pointer:
    return "pointer";
  case LogicSortKind::Heap:
    return "heap";
  case LogicSortKind::Seq:
  case LogicSortKind::Set:
  case LogicSortKind::Multiset:
  case LogicSortKind::Map:
    return logicSortName(Sort.Kind);
  }
  return "invalid";
}

std::string verify::formatLogicFeatures(LogicFeatureSet Features) {
  struct NamedFeature {
    LogicFeature Feature;
    const char *Name;
  };
  static constexpr NamedFeature Names[] = {
      {LogicFeature::MathematicalIntegers, "mathematical-integers"},
      {LogicFeature::BitVectors, "bit-vectors"},
      {LogicFeature::Pointers, "pointers"},
      {LogicFeature::HeapArrays, "heap-arrays"},
      {LogicFeature::Quantifiers, "quantifiers"},
      {LogicFeature::SpecFunctions, "spec-functions"},
      {LogicFeature::HeapFunctions, "heap-functions"},
      {LogicFeature::Sequences, "sequences"},
      {LogicFeature::Collections, "collections"},
  };
  std::string Result;
  for (const NamedFeature &Named : Names) {
    if (!(Features & logicFeature(Named.Feature)))
      continue;
    if (!Result.empty())
      Result += ", ";
    Result += Named.Name;
  }
  return Result.empty() ? "none" : Result;
}

static LogicSort logicSortFor(VTypeKind Kind, VIntMode Mode, unsigned BitWidth,
                              bool IsSigned) {
  if (Kind == VTypeKind::Bool)
    return LogicSort::boolSort();
  if (Kind == VTypeKind::Seq)
    return LogicSort::collection(LogicSortKind::Seq);
  if (Kind == VTypeKind::Set)
    return LogicSort::collection(LogicSortKind::Set);
  if (Kind == VTypeKind::Multiset)
    return LogicSort::collection(LogicSortKind::Multiset);
  if (Kind == VTypeKind::Map)
    return LogicSort::collection(LogicSortKind::Map);
  if (Kind == VTypeKind::Ptr)
    return LogicSort::pointer();
  if (Kind != VTypeKind::Int32 && Kind != VTypeKind::Int64)
    return {};
  if (Mode == VIntMode::Math)
    return LogicSort::mathematicalInteger(BitWidth, IsSigned);
  return LogicSort::bitVector(BitWidth, IsSigned);
}

static LogicOverflowOp logicOverflowOp(VOverflowOp Op) {
  switch (Op) {
  case VOverflowOp::Add:
    return LogicOverflowOp::Add;
  case VOverflowOp::Sub:
    return LogicOverflowOp::Sub;
  case VOverflowOp::Mul:
    return LogicOverflowOp::Mul;
  case VOverflowOp::Neg:
    return LogicOverflowOp::Neg;
  case VOverflowOp::SDiv:
    return LogicOverflowOp::SignedDiv;
  }
  llvm_unreachable("unknown VCR overflow operation");
}

ObligationKind verify::obligationKind(ProofObligationKind Kind) {
  switch (Kind) {
  case ProofObligationKind::Assertion:
    return ObligationKind::Assertion;
  case ProofObligationKind::Postcondition:
    return ObligationKind::Postcondition;
  case ProofObligationKind::Unwinding:
    return ObligationKind::Unwinding;
  case ProofObligationKind::Precondition:
    return ObligationKind::Precondition;
  case ProofObligationKind::InvariantEntry:
    return ObligationKind::InvariantEntry;
  case ProofObligationKind::InvariantPreserved:
    return ObligationKind::InvariantPreserved;
  case ProofObligationKind::Termination:
    return ObligationKind::Termination;
  case ProofObligationKind::TypeInvariant:
    return ObligationKind::TypeInvariant;
  case ProofObligationKind::Recommends:
    return ObligationKind::Recommends;
  case ProofObligationKind::Overflow:
    return ObligationKind::Overflow;
  case ProofObligationKind::DivisionByZero:
    return ObligationKind::DivisionByZero;
  case ProofObligationKind::Shift:
    return ObligationKind::Shift;
  case ProofObligationKind::Bounds:
    return ObligationKind::Bounds;
  case ProofObligationKind::Dereference:
    return ObligationKind::Dereference;
  case ProofObligationKind::Initialization:
    return ObligationKind::Initialization;
  case ProofObligationKind::PointerDifference:
    return ObligationKind::PointerDifference;
  case ProofObligationKind::PointerValidity:
    return ObligationKind::PointerValidity;
  case ProofObligationKind::Aliasing:
    return ObligationKind::Aliasing;
  case ProofObligationKind::Frame:
    return ObligationKind::Frame;
  case ProofObligationKind::Deallocation:
    return ObligationKind::Deallocation;
  case ProofObligationKind::MissingReturn:
    return ObligationKind::MissingReturn;
  case ProofObligationKind::Unreachable:
    return ObligationKind::Unreachable;
  case ProofObligationKind::BuiltinArgument:
    return ObligationKind::BuiltinArgument;
  case ProofObligationKind::Unsupported:
    return ObligationKind::Unsupported;
  }
  llvm_unreachable("unknown VCR proof-obligation kind");
}

const char *verify::obligationKindName(ObligationKind Kind) {
  switch (Kind) {
  case ObligationKind::Assertion:
    return "assertion";
  case ObligationKind::Postcondition:
    return "postcondition";
  case ObligationKind::Unwinding:
    return "unwinding";
  case ObligationKind::Precondition:
    return "precondition";
  case ObligationKind::InvariantEntry:
    return "invariant-entry";
  case ObligationKind::InvariantPreserved:
    return "invariant-preserved";
  case ObligationKind::Termination:
    return "termination";
  case ObligationKind::TypeInvariant:
    return "type-invariant";
  case ObligationKind::Recommends:
    return "recommends";
  case ObligationKind::Overflow:
    return "overflow";
  case ObligationKind::DivisionByZero:
    return "division-by-zero";
  case ObligationKind::Shift:
    return "shift";
  case ObligationKind::Bounds:
    return "bounds";
  case ObligationKind::Dereference:
    return "dereference";
  case ObligationKind::Initialization:
    return "initialization";
  case ObligationKind::PointerDifference:
    return "pointer-difference";
  case ObligationKind::PointerValidity:
    return "pointer-validity";
  case ObligationKind::Aliasing:
    return "aliasing";
  case ObligationKind::Frame:
    return "frame";
  case ObligationKind::Deallocation:
    return "deallocation";
  case ObligationKind::MissingReturn:
    return "missing-return";
  case ObligationKind::Unreachable:
    return "unreachable";
  case ObligationKind::BuiltinArgument:
    return "builtin-argument";
  case ObligationKind::Unsupported:
    return "unsupported";
  }
  llvm_unreachable("unknown obligation kind");
}

static void setBoolSort(VCExpr &Expr) { Expr.Sort = LogicSort::boolSort(); }

static void setHeapSort(VCExpr &Expr) { Expr.Sort = LogicSort::heap(); }

static std::unique_ptr<VExpr> pointerProvenance(const VExpr *E) {
  while (E && E->K == VExpr::Cast)
    E = static_cast<const VCastExpr *>(E)->Inner.get();
  if (E && E->K == VExpr::BinOp) {
    const auto *B = static_cast<const VBinOpExpr *>(E);
    if ((B->Op == VBinOp::Add || B->Op == VBinOp::Sub) &&
        B->Lhs->Ty.Kind == VTypeKind::Ptr)
      return pointerProvenance(B->Lhs.get());
  }
  if (!E || E->K != VExpr::Var)
    return nullptr;
  const auto *V = static_cast<const VVarExpr *>(E);
  if (V->ProvenanceVariable.empty())
    return nullptr;
  return std::make_unique<VVarExpr>(V->ProvenanceVariable, VType::makePtr(),
                                    V->Loc);
}

static std::unique_ptr<VCExpr> vcTrue() {
  auto Result = std::make_unique<VCExpr>(VCExpr::True);
  setBoolSort(*Result);
  return Result;
}

static std::unique_ptr<VCExpr> vcAnd(std::unique_ptr<VCExpr> A,
                                     std::unique_ptr<VCExpr> B) {
  if (!A)
    return B;
  if (!B)
    return A;
  auto N = std::make_unique<VCExpr>(VCExpr::And);
  setBoolSort(*N);
  N->Loc = A->Loc;
  N->Children.push_back(std::move(A));
  N->Children.push_back(std::move(B));
  return N;
}

static std::unique_ptr<VCExpr> vcNot(std::unique_ptr<VCExpr> E) {
  auto N = std::make_unique<VCExpr>(VCExpr::Not);
  setBoolSort(*N);
  if (E)
    N->Loc = E->Loc;
  N->Children.push_back(std::move(E));
  return N;
}

static std::unique_ptr<VCExpr> vcOr(std::unique_ptr<VCExpr> A,
                                    std::unique_ptr<VCExpr> B) {
  if (!A)
    return B;
  if (!B)
    return A;
  auto N = std::make_unique<VCExpr>(VCExpr::Or);
  setBoolSort(*N);
  N->Loc = A->Loc;
  N->Children.push_back(std::move(A));
  N->Children.push_back(std::move(B));
  return N;
}

static bool containsHeapSelect(const VCExpr *E) {
  if (!E)
    return false;
  if (E->K == VCExpr::Select)
    return true;
  for (const auto &Child : E->Children)
    if (containsHeapSelect(Child.get()))
      return true;
  return false;
}

static bool equalLogicExpr(const LogicExpr *Left, const LogicExpr *Right) {
  if (Left == Right)
    return true;
  if (!Left || !Right)
    return false;
  if (Left->K != Right->K || Left->Sort.Kind != Right->Sort.Kind ||
      Left->Sort.BitWidth != Right->Sort.BitWidth ||
      Left->Sort.Signedness != Right->Sort.Signedness ||
      Left->IntVal != Right->IntVal || Left->BoolVal != Right->BoolVal ||
      Left->Name != Right->Name || Left->Binder != Right->Binder ||
      Left->OverflowOp != Right->OverflowOp ||
      Left->CollectionOp != Right->CollectionOp ||
      Left->SpecCallee != Right->SpecCallee ||
      Left->Children.size() != Right->Children.size())
    return false;
  for (unsigned I = 0; I != Left->Children.size(); ++I)
    if (!equalLogicExpr(Left->Children[I].get(), Right->Children[I].get()))
      return false;
  return true;
}

static std::unique_ptr<VCExpr>
buildCompleteGoal(const std::vector<Obligation> &Obligations) {
  if (Obligations.empty())
    return vcTrue();
  auto Complete = cloneLogicExpr(Obligations.front().Goal.get());
  for (unsigned I = 1; I != Obligations.size(); ++I)
    Complete =
        vcAnd(std::move(Complete), cloneLogicExpr(Obligations[I].Goal.get()));
  return Complete;
}

static bool isExactNegation(const LogicExpr *Query, const LogicExpr *Goal) {
  return Query && Query->K == LogicExpr::Not &&
         Query->Sort.Kind == LogicSortKind::Bool &&
         Query->Children.size() == 1 &&
         equalLogicExpr(Query->Children.front().get(), Goal);
}

static bool containsEmbeddedNul(llvm::StringRef Value) {
  return Value.contains('\0');
}

static bool isCanonicalIntegerLiteral(llvm::StringRef Value) {
  constexpr size_t MaxIntegerDigits = 4096;
  if (Value.empty() || Value.size() > MaxIntegerDigits)
    return false;
  size_t I = Value.front() == '-' ? 1 : 0;
  if (I == Value.size())
    return false;
  if (Value[I] == '0')
    return I == 0 && Value.size() == 1;
  if (Value[I] < '1' || Value[I] > '9')
    return false;
  for (++I; I != Value.size(); ++I)
    if (Value[I] < '0' || Value[I] > '9')
      return false;
  return true;
}

static std::unique_ptr<VCExpr> vcBinary(VCExpr::Kind Kind,
                                        std::unique_ptr<VCExpr> L,
                                        std::unique_ptr<VCExpr> R) {
  auto N = std::make_unique<VCExpr>(Kind);
  setBoolSort(*N);
  N->Loc = L->Loc;
  N->Children.push_back(std::move(L));
  N->Children.push_back(std::move(R));
  return N;
}

static std::unique_ptr<VCExpr> mathLimit(unsigned BitWidth, bool IsSigned,
                                         bool Minimum) {
  llvm::APInt Value = Minimum
                          ? (IsSigned ? llvm::APInt::getSignedMinValue(BitWidth)
                                      : llvm::APInt(BitWidth, 0))
                          : (IsSigned ? llvm::APInt::getSignedMaxValue(BitWidth)
                                      : llvm::APInt::getMaxValue(BitWidth));
  llvm::SmallString<64> Buffer;
  Value.toString(Buffer, 10, IsSigned);
  auto N = std::make_unique<VCExpr>(VCExpr::IntLit);
  N->IntVal = std::string(Buffer);
  N->Sort = LogicSort::mathematicalInteger(BitWidth, IsSigned);
  return N;
}

static bool validateLogicSort(const LogicSort &Sort, std::string &Error) {
  if (Sort.Kind == LogicSortKind::Invalid) {
    Error = "invalid sort in obligation IR";
    return false;
  }
  if (Sort.Kind == LogicSortKind::BitVector ||
      Sort.Kind == LogicSortKind::MathematicalInteger) {
    if (Sort.BitWidth == 0) {
      Error = "zero-width bitvector in obligation IR";
      return false;
    }
    if (Sort.BitWidth > MaxLogicIntegerBitWidth) {
      Error = "integer width exceeds the obligation IR limit";
      return false;
    }
  } else if (Sort.BitWidth != 0) {
    Error = "non-integer sort has a bit width in obligation IR";
    return false;
  }
  if (Sort.Kind == LogicSortKind::Bool || Sort.Kind == LogicSortKind::Heap ||
      Sort.isCollection()) {
    if (Sort.Signedness != LogicSignedness::None) {
      Error = "non-numeric sort has signedness in obligation IR";
      return false;
    }
  } else if (Sort.Kind == LogicSortKind::Pointer) {
    if (Sort.Signedness != LogicSignedness::Unsigned) {
      Error = "pointer sort is not unsigned in obligation IR";
      return false;
    }
  } else if (Sort.Signedness == LogicSignedness::None) {
    Error = "integer sort lacks signedness in obligation IR";
    return false;
  }
  return true;
}

static bool validateSource(const ObligationSource &Source, std::string &Error) {
  const bool HasStart =
      !Source.File.empty() || Source.Line != 0 || Source.Column != 0;
  const bool HasEnd = Source.EndLine != 0 || Source.EndColumn != 0;
  if (!HasStart) {
    if (!HasEnd)
      return true;
    Error = "source range has an end without a start";
    return false;
  }
  if (Source.File.empty() || Source.Line == 0 || Source.Column == 0) {
    Error = "source range has an incomplete start";
    return false;
  }
  if (!HasEnd)
    return true;
  if (Source.EndLine == 0 || Source.EndColumn == 0) {
    Error = "source range has an incomplete end";
    return false;
  }
  if (Source.EndLine < Source.Line ||
      (Source.EndLine == Source.Line && Source.EndColumn < Source.Column)) {
    Error = "source range end precedes its start";
    return false;
  }
  if ((Source.BeginLine == 0) != (Source.BeginColumn == 0)) {
    Error = "source range has an incomplete begin";
    return false;
  }
  if (Source.BeginLine > Source.Line ||
      (Source.BeginLine == Source.Line && Source.BeginColumn > Source.Column)) {
    Error = "source range begins after its anchor";
    return false;
  }
  return true;
}

static bool
validateLogicExpr(const LogicExpr *Expr, std::string &Error,
                  llvm::DenseSet<const LogicExpr *> *Valid = nullptr);

static bool validateLogicNode(const LogicExpr *Expr, std::string &Error,
                              llvm::DenseSet<const LogicExpr *> *Valid) {
  if (!Expr) {
    Error = "null term in obligation IR";
    return false;
  }
  if (containsEmbeddedNul(Expr->Source.File)) {
    Error = "embedded NUL in obligation term source";
    return false;
  }
  if (!validateSource(Expr->Source, Error))
    return false;
  if (!validateLogicSort(Expr->Sort, Error))
    return false;
  if (containsEmbeddedNul(Expr->IntVal) || containsEmbeddedNul(Expr->Name) ||
      containsEmbeddedNul(Expr->Binder) ||
      containsEmbeddedNul(Expr->SpecCallee)) {
    Error = "embedded NUL in obligation term";
    return false;
  }
  if ((Expr->K != LogicExpr::IntLit && Expr->IntVal != "0") ||
      (Expr->K != LogicExpr::BoolLit && Expr->BoolVal) ||
      (Expr->K != LogicExpr::Var && !Expr->Name.empty()) ||
      (Expr->K != LogicExpr::Forall && Expr->K != LogicExpr::Exists &&
       !Expr->Binder.empty()) ||
      (Expr->K != LogicExpr::NoOverflow &&
       Expr->OverflowOp != LogicOverflowOp::Add) ||
      (Expr->K != LogicExpr::Collection &&
       Expr->CollectionOp != LogicCollectionOp::SeqEmpty) ||
      (Expr->K != LogicExpr::SpecCall && !Expr->SpecCallee.empty())) {
    Error = "inactive payload is set in obligation term";
    return false;
  }
  for (const auto &Child : Expr->Children)
    if (!validateLogicExpr(Child.get(), Error, Valid))
      return false;

  auto requireArity = [&](unsigned Minimum, unsigned Maximum) {
    if (Expr->Children.size() >= Minimum && Expr->Children.size() <= Maximum)
      return true;
    Error = "malformed obligation term: unexpected operand count";
    return false;
  };
  auto sameSort = [](const LogicSort &Left, const LogicSort &Right) {
    if (Left.Kind != Right.Kind)
      return false;
    if (Left.Kind == LogicSortKind::MathematicalInteger)
      return true;
    return Left.BitWidth == Right.BitWidth &&
           Left.Signedness == Right.Signedness;
  };
  auto requireSort = [&](LogicSortKind Kind, const char *Message) {
    if (Expr->Sort.Kind == Kind)
      return true;
    Error = Message;
    return false;
  };
  auto requireChildSort = [&](unsigned Index, LogicSortKind Kind,
                              const char *Message) {
    if (Index < Expr->Children.size() &&
        Expr->Children[Index]->Sort.Kind == Kind)
      return true;
    Error = Message;
    return false;
  };
  auto isArithmeticSort = [](LogicSortKind Kind) {
    return Kind == LogicSortKind::MathematicalInteger ||
           Kind == LogicSortKind::BitVector || Kind == LogicSortKind::Pointer;
  };
  switch (Expr->K) {
  case VCExpr::True:
  case VCExpr::False:
  case VCExpr::BoolLit:
    return requireArity(0, 0) &&
           requireSort(LogicSortKind::Bool,
                       "boolean literal has a non-boolean sort");
  case VCExpr::IntLit:
    if (!requireArity(0, 0))
      return false;
    if (!isCanonicalIntegerLiteral(Expr->IntVal)) {
      Error = "integer literal is not canonical signed decimal";
      return false;
    }
    if (Expr->Sort.Kind == LogicSortKind::MathematicalInteger ||
        Expr->Sort.Kind == LogicSortKind::BitVector ||
        Expr->Sort.Kind == LogicSortKind::Pointer)
      return true;
    Error = "integer literal has a non-numeric sort";
    return false;
  case VCExpr::Var:
    if (Expr->Name.empty()) {
      Error = "logical variable has no identity";
      return false;
    }
    return requireArity(0, 0);
  case VCExpr::Not:
    return requireArity(1, 1) &&
           requireSort(LogicSortKind::Bool,
                       "logical negation has a non-boolean result") &&
           requireChildSort(0, LogicSortKind::Bool,
                            "logical negation has a non-boolean operand");
  case VCExpr::Neg:
    if (!requireArity(1, 1))
      return false;
    if (!sameSort(Expr->Sort, Expr->Children[0]->Sort)) {
      Error = "unary arithmetic changes its operand sort";
      return false;
    }
    if (!isArithmeticSort(Expr->Sort.Kind)) {
      Error = "arithmetic negation has a non-numeric operand";
      return false;
    }
    return true;
  case VCExpr::BitNot:
    if (!requireArity(1, 1) ||
        !requireSort(LogicSortKind::BitVector,
                     "bitwise complement has a non-bitvector result") ||
        !sameSort(Expr->Sort, Expr->Children[0]->Sort)) {
      Error = "bitwise complement changes its operand sort";
      return false;
    }
    return true;
  case VCExpr::ValidPtr:
    return requireArity(1, 1) &&
           requireSort(LogicSortKind::Bool,
                       "pointer-validity predicate has a non-boolean result") &&
           requireChildSort(0, LogicSortKind::Pointer,
                            "pointer-validity predicate has a non-pointer "
                            "operand");
  case VCExpr::IntToBv:
    if (!requireArity(1, 1) ||
        !requireSort(LogicSortKind::BitVector,
                     "int-to-bitvector conversion has a non-bitvector result"))
      return false;
    if (Expr->Children[0]->Sort.Kind != LogicSortKind::MathematicalInteger &&
        Expr->Children[0]->Sort.Kind != LogicSortKind::Pointer) {
      Error = "int-to-bitvector conversion has a non-integer operand";
      return false;
    }
    return true;
  case VCExpr::BvToInt:
    return requireArity(1, 1) &&
           requireSort(
               LogicSortKind::MathematicalInteger,
               "bitvector-to-int conversion has a non-integer result") &&
           requireChildSort(0, LogicSortKind::BitVector,
                            "bitvector-to-int conversion has a non-bitvector "
                            "operand");
  case VCExpr::BvResize:
    return requireArity(1, 1) &&
           requireSort(LogicSortKind::BitVector,
                       "bitvector resize has a non-bitvector result") &&
           requireChildSort(0, LogicSortKind::BitVector,
                            "bitvector resize has a non-bitvector operand");
  case VCExpr::And:
  case VCExpr::Or:
    if (!requireArity(2, 2) ||
        !requireSort(LogicSortKind::Bool,
                     "logical connective has a non-boolean result"))
      return false;
    for (const auto &Child : Expr->Children)
      if (Child->Sort.Kind != LogicSortKind::Bool) {
        Error = "logical connective has a non-boolean operand";
        return false;
      }
    return true;
  case VCExpr::Eq:
  case VCExpr::Ne:
    if (!requireArity(2, 2) ||
        !requireSort(LogicSortKind::Bool, "equality has a non-boolean result"))
      return false;
    if (!sameSort(Expr->Children[0]->Sort, Expr->Children[1]->Sort)) {
      Error = "equality operands have different logic sorts";
      return false;
    }
    return true;
  case VCExpr::Lt:
  case VCExpr::Le:
  case VCExpr::Gt:
  case VCExpr::Ge:
    if (!requireArity(2, 2) ||
        !requireSort(LogicSortKind::Bool,
                     "comparison has a non-boolean result"))
      return false;
    if (!sameSort(Expr->Children[0]->Sort, Expr->Children[1]->Sort)) {
      Error = "comparison operands have different logic sorts";
      return false;
    }
    if (!isArithmeticSort(Expr->Children[0]->Sort.Kind)) {
      Error = "ordered comparison has non-numeric operands";
      return false;
    }
    if (Expr->Children[0]->Sort.Kind == LogicSortKind::BitVector &&
        Expr->Children[0]->Sort.Signedness !=
            Expr->Children[1]->Sort.Signedness) {
      Error = "bitvector comparison operands have different signedness";
      return false;
    }
    return true;
  case VCExpr::Add:
  case VCExpr::Sub:
    if (!requireArity(2, 2))
      return false;
    if (Expr->Sort.Kind == LogicSortKind::Pointer) {
      const LogicSortKind Left = Expr->Children[0]->Sort.Kind;
      const LogicSortKind Right = Expr->Children[1]->Sort.Kind;
      const bool Valid =
          (Left == LogicSortKind::Pointer ||
           Left == LogicSortKind::MathematicalInteger) &&
          (Right == LogicSortKind::Pointer ||
           Right == LogicSortKind::MathematicalInteger) &&
          (Left == LogicSortKind::Pointer || Right == LogicSortKind::Pointer);
      if (!Valid)
        Error = "pointer arithmetic has invalid operand sorts";
      return Valid;
    }
    if (!isArithmeticSort(Expr->Sort.Kind) ||
        !sameSort(Expr->Sort, Expr->Children[0]->Sort) ||
        !sameSort(Expr->Sort, Expr->Children[1]->Sort)) {
      Error = "arithmetic term " +
              std::to_string(static_cast<unsigned>(Expr->K)) +
              " has result sort " + logicSortName(Expr->Sort.Kind) +
              ", left sort " + logicSortName(Expr->Children[0]->Sort.Kind) +
              ", and right sort " + logicSortName(Expr->Children[1]->Sort.Kind);
      return false;
    }
    return true;
  case VCExpr::Mul:
  case VCExpr::Div:
  case VCExpr::Rem:
    if (!requireArity(2, 2))
      return false;
    if (!isArithmeticSort(Expr->Sort.Kind) ||
        !sameSort(Expr->Sort, Expr->Children[0]->Sort) ||
        !sameSort(Expr->Sort, Expr->Children[1]->Sort)) {
      Error = "arithmetic term " +
              std::to_string(static_cast<unsigned>(Expr->K)) +
              " has result sort " + logicSortName(Expr->Sort.Kind) +
              ", left sort " + logicSortName(Expr->Children[0]->Sort.Kind) +
              ", and right sort " + logicSortName(Expr->Children[1]->Sort.Kind);
      return false;
    }
    return true;
  case VCExpr::BitAnd:
  case VCExpr::BitOr:
  case VCExpr::BitXor:
    if (!requireArity(2, 2) || Expr->Sort.Kind != LogicSortKind::BitVector ||
        !sameSort(Expr->Sort, Expr->Children[0]->Sort) ||
        !sameSort(Expr->Sort, Expr->Children[1]->Sort)) {
      Error = "bitwise term has inconsistent bitvector sorts";
      return false;
    }
    return true;
  case VCExpr::Shl:
  case VCExpr::Shr:
    if (!requireArity(2, 2) || Expr->Sort.Kind != LogicSortKind::BitVector ||
        !sameSort(Expr->Sort, Expr->Children[0]->Sort) ||
        Expr->Children[1]->Sort.Kind != LogicSortKind::BitVector ||
        Expr->Children[1]->Sort.BitWidth != Expr->Sort.BitWidth) {
      Error = "shift term has inconsistent bitvector sorts";
      return false;
    }
    return true;
  case VCExpr::Ite:
    if (!requireArity(3, 3) ||
        !requireChildSort(0, LogicSortKind::Bool,
                          "conditional has a non-boolean condition"))
      return false;
    if (!sameSort(Expr->Sort, Expr->Children[1]->Sort) ||
        !sameSort(Expr->Sort, Expr->Children[2]->Sort)) {
      Error = "conditional branches and result have different logic sorts";
      return false;
    }
    return true;
  case VCExpr::Select:
    return requireArity(2, 2) &&
           requireChildSort(0, LogicSortKind::Heap,
                            "heap selection has a non-heap operand") &&
           requireChildSort(1, LogicSortKind::Pointer,
                            "heap selection has a non-pointer address") &&
           Expr->Sort.Kind != LogicSortKind::Heap;
  case VCExpr::Store:
    return requireArity(4, 4) &&
           requireSort(LogicSortKind::Bool,
                       "heap store relation has a non-boolean result") &&
           requireChildSort(0, LogicSortKind::Heap,
                            "heap store has a non-heap input") &&
           requireChildSort(1, LogicSortKind::Pointer,
                            "heap store has a non-pointer address") &&
           Expr->Children[2]->Sort.Kind != LogicSortKind::Heap &&
           requireChildSort(3, LogicSortKind::Heap,
                            "heap store has a non-heap output");
  case VCExpr::Collection: {
    // The operand and result sorts of each operation.
    using K = LogicSortKind;
    struct Shape {
      std::vector<K> Operands;
      K Result;
    };
    auto shape = [](LogicCollectionOp Op) -> Shape {
      switch (Op) {
      case LogicCollectionOp::SeqEmpty:
        return {{}, K::Seq};
      case LogicCollectionOp::SeqUnit:
        return {{K::MathematicalInteger}, K::Seq};
      case LogicCollectionOp::SeqLength:
        return {{K::Seq}, K::MathematicalInteger};
      case LogicCollectionOp::SeqIndex:
        return {{K::Seq, K::MathematicalInteger}, K::MathematicalInteger};
      case LogicCollectionOp::SeqPush:
        return {{K::Seq, K::MathematicalInteger}, K::Seq};
      case LogicCollectionOp::SeqSubrange:
        return {{K::Seq, K::MathematicalInteger, K::MathematicalInteger},
                K::Seq};
      case LogicCollectionOp::SeqConcat:
        return {{K::Seq, K::Seq}, K::Seq};
      case LogicCollectionOp::SeqContains:
        return {{K::Seq, K::MathematicalInteger}, K::Bool};
      case LogicCollectionOp::SetEmpty:
        return {{}, K::Set};
      case LogicCollectionOp::SetInsert:
      case LogicCollectionOp::SetRemove:
        return {{K::Set, K::MathematicalInteger}, K::Set};
      case LogicCollectionOp::SetContains:
        return {{K::Set, K::MathematicalInteger}, K::Bool};
      case LogicCollectionOp::SetUnion:
      case LogicCollectionOp::SetIntersect:
      case LogicCollectionOp::SetDifference:
        return {{K::Set, K::Set}, K::Set};
      case LogicCollectionOp::SetSubset:
        return {{K::Set, K::Set}, K::Bool};
      case LogicCollectionOp::MultisetEmpty:
        return {{}, K::Multiset};
      case LogicCollectionOp::MultisetInsert:
      case LogicCollectionOp::MultisetRemove:
        return {{K::Multiset, K::MathematicalInteger}, K::Multiset};
      case LogicCollectionOp::MultisetCount:
        return {{K::Multiset, K::MathematicalInteger}, K::MathematicalInteger};
      case LogicCollectionOp::MapEmpty:
        return {{}, K::Map};
      case LogicCollectionOp::MapInsert:
        return {{K::Map, K::MathematicalInteger, K::MathematicalInteger},
                K::Map};
      case LogicCollectionOp::MapRemove:
        return {{K::Map, K::MathematicalInteger}, K::Map};
      case LogicCollectionOp::MapContains:
        return {{K::Map, K::MathematicalInteger}, K::Bool};
      case LogicCollectionOp::MapGet:
        return {{K::Map, K::MathematicalInteger}, K::MathematicalInteger};
      }
      return {{}, K::Invalid};
    };
    const Shape Expected = shape(Expr->CollectionOp);
    if (Expr->Children.size() != Expected.Operands.size()) {
      Error = std::string("collection operation ") +
              logicCollectionOpName(Expr->CollectionOp) +
              " has the wrong operand count";
      return false;
    }
    for (size_t I = 0; I != Expected.Operands.size(); ++I)
      if (Expr->Children[I]->Sort.Kind != Expected.Operands[I]) {
        Error = std::string("collection operation ") +
                logicCollectionOpName(Expr->CollectionOp) +
                " has an operand of sort " +
                logicSortName(Expr->Children[I]->Sort.Kind);
        return false;
      }
    if (Expr->Sort.Kind != Expected.Result) {
      Error = std::string("collection operation ") +
              logicCollectionOpName(Expr->CollectionOp) +
              " has result sort " + logicSortName(Expr->Sort.Kind);
      return false;
    }
    return true;
  }
  case VCExpr::HeapFrame:
    if (Expr->Children.size() < 2 || Expr->Children.size() % 2 != 0) {
      Error = "heap frame has the wrong operand count";
      return false;
    }
    if (!requireSort(LogicSortKind::Bool,
                     "heap frame relation has a non-boolean result") ||
        !requireChildSort(0, LogicSortKind::Heap,
                          "heap frame has a non-heap input") ||
        !requireChildSort(1, LogicSortKind::Heap,
                          "heap frame has a non-heap output"))
      return false;
    for (size_t I = 2; I < Expr->Children.size(); ++I)
      if (Expr->Children[I]->Sort.Kind != LogicSortKind::Pointer) {
        Error = "heap frame has a non-pointer bound";
        return false;
      }
    return true;
  case VCExpr::Forall:
  case VCExpr::Exists:
    if (Expr->Binder.empty()) {
      Error = "quantifier has no binder identity";
      return false;
    }
    // [Lo, Hi, Body], or [Body] over all integers.
    if (Expr->Children.size() == 1)
      return requireSort(LogicSortKind::Bool,
                         "quantifier has a non-boolean result") &&
             requireChildSort(0, LogicSortKind::Bool,
                              "quantifier has a non-boolean body");
    return requireArity(3, 3) &&
           requireSort(LogicSortKind::Bool,
                       "quantifier has a non-boolean result") &&
           requireChildSort(0, LogicSortKind::MathematicalInteger,
                            "quantifier has a non-integer lower bound") &&
           requireChildSort(1, LogicSortKind::MathematicalInteger,
                            "quantifier has a non-integer upper bound") &&
           requireChildSort(2, LogicSortKind::Bool,
                            "quantifier has a non-boolean body");
  case VCExpr::NoOverflow:
    if (!requireArity(1, 2) ||
        !requireSort(LogicSortKind::Bool,
                     "overflow predicate has a non-boolean result"))
      return false;
    if ((Expr->OverflowOp == LogicOverflowOp::Neg) !=
        (Expr->Children.size() == 1)) {
      Error = "overflow predicate has the wrong operand count";
      return false;
    }
    for (const auto &Child : Expr->Children)
      if (Child->Sort.Kind != LogicSortKind::BitVector) {
        Error = "overflow predicate has a non-bitvector operand";
        return false;
      }
    return true;
  case VCExpr::SpecCall:
    if (Expr->SpecCallee.empty()) {
      Error = "spec application has no callee identity";
      return false;
    }
    return true;
  }
  Error = "unknown obligation term kind";
  return false;
}

/// With \p Valid, a term in it is not checked again, and a term that passes
/// joins it: the goals of a module share the terms of their assumptions.
static bool validateLogicExpr(const LogicExpr *Expr, std::string &Error,
                              llvm::DenseSet<const LogicExpr *> *Valid) {
  if (Valid && Valid->contains(Expr))
    return true;
  if (!validateLogicNode(Expr, Error, Valid))
    return false;
  if (Valid)
    Valid->insert(Expr);
  return true;
}

static void collectQuantifierBinders(const LogicExpr *Expr,
                                     std::set<std::string> &Binders) {
  if (!Expr)
    return;
  if (Expr->K == LogicExpr::Forall || Expr->K == LogicExpr::Exists)
    Binders.insert(Expr->Binder);
  for (const auto &Child : Expr->Children)
    collectQuantifierBinders(Child.get(), Binders);
}

static bool equivalentVariableSort(const LogicSort &Left,
                                   const LogicSort &Right) {
  if (Left.Kind != Right.Kind)
    return false;
  if (Left.Kind == LogicSortKind::MathematicalInteger)
    return true;
  return Left.BitWidth == Right.BitWidth && Left.Signedness == Right.Signedness;
}

static bool validateVariableScopes(
    const LogicExpr *Expr, const std::set<std::string> &AllBinders,
    std::set<std::string> Bound,
    std::map<std::string, LogicSort> &FreeVariables, std::string &Error) {
  if (!Expr)
    return false;
  if ((Expr->K == LogicExpr::Forall || Expr->K == LogicExpr::Exists))
    Bound.insert(Expr->Binder);
  if (Expr->K == LogicExpr::Var) {
    if (Bound.count(Expr->Name)) {
      if (Expr->Sort.Kind != LogicSortKind::MathematicalInteger) {
        Error = "quantifier binder occurrence is not a mathematical integer";
        return false;
      }
    } else {
      if (AllBinders.count(Expr->Name)) {
        Error = "quantifier binder collides with a free variable";
        return false;
      }
      auto [It, Inserted] = FreeVariables.emplace(Expr->Name, Expr->Sort);
      if (!Inserted && !equivalentVariableSort(It->second, Expr->Sort)) {
        Error = "logical variable has inconsistent sorts: " + Expr->Name;
        return false;
      }
    }
  }
  for (const auto &Child : Expr->Children)
    if (!validateVariableScopes(Child.get(), AllBinders, Bound, FreeVariables,
                                Error))
      return false;
  return true;
}

static bool
validateVariableScopes(const LogicExpr *Expr,
                       std::map<std::string, LogicSort> &FreeVariables,
                       std::string &Error) {
  std::set<std::string> Binders;
  collectQuantifierBinders(Expr, Binders);
  return validateVariableScopes(Expr, Binders, {}, FreeVariables, Error);
}

namespace {
/// The quantifier binders of each term of a module, and the binder names
/// free in it, as interned sets, computed once for each term the module's
/// roots share. Every binder name of the module is registered before a free
/// set is computed, so a free set holds every binder name of its term's root
/// that occurs free in the term.
class BinderSummaries {
public:
  explicit BinderSummaries(llvm::ArrayRef<const LogicExpr *> Roots) {
    for (const LogicExpr *Root : Roots)
      bindersOf(Root);
    Complete = true;
  }

  bool covers(const LogicExpr *Root) const { return Binders.count(Root); }

  std::optional<unsigned> nameId(llvm::StringRef Name) const {
    auto It = Names.find(Name);
    if (It == Names.end())
      return std::nullopt;
    return It->second;
  }

  unsigned bindersOf(const LogicExpr *Expr) {
    if (!Expr)
      return 0;
    if (auto It = Binders.find(Expr); It != Binders.end())
      return It->second;
    unsigned Set = 0;
    if (Expr->K == LogicExpr::Forall || Expr->K == LogicExpr::Exists)
      Set =
          with(0, Names.try_emplace(Expr->Binder, Names.size()).first->second);
    for (const auto &Child : Expr->Children)
      Set = unite(Set, bindersOf(Child.get()));
    Binders[Expr] = Set;
    return Set;
  }

  unsigned freeBindersOf(const LogicExpr *Expr) {
    assert(Complete && "binder names are registered first");
    if (!Expr)
      return 0;
    if (auto It = FreeBinders.find(Expr); It != FreeBinders.end())
      return It->second;
    unsigned Set = 0;
    if (Expr->K == LogicExpr::Var)
      if (auto Id = nameId(Expr->Name))
        Set = with(0, *Id);
    for (const auto &Child : Expr->Children)
      Set = unite(Set, freeBindersOf(Child.get()));
    if (Expr->K == LogicExpr::Forall || Expr->K == LogicExpr::Exists)
      Set = without(Set, *nameId(Expr->Binder));
    FreeBinders[Expr] = Set;
    return Set;
  }

  bool contains(unsigned Set, unsigned Name) const {
    return std::binary_search(Sets[Set].begin(), Sets[Set].end(), Name);
  }

  bool meet(unsigned Left, unsigned Right) const {
    for (unsigned Name : Sets[Left])
      if (contains(Right, Name))
        return true;
    return false;
  }

  unsigned with(unsigned Set, unsigned Name) {
    if (contains(Set, Name))
      return Set;
    std::vector<unsigned> Members = Sets[Set];
    Members.insert(llvm::lower_bound(Members, Name), Name);
    return intern(std::move(Members));
  }

private:
  llvm::StringMap<unsigned> Names;
  std::vector<std::vector<unsigned>> Sets{{}};
  std::map<std::vector<unsigned>, unsigned> SetIds{{{}, 0}};
  llvm::DenseMap<std::pair<unsigned, unsigned>, unsigned> Unions;
  llvm::DenseMap<const LogicExpr *, unsigned> Binders;
  llvm::DenseMap<const LogicExpr *, unsigned> FreeBinders;
  bool Complete = false;

  unsigned intern(std::vector<unsigned> Members) {
    auto [It, Inserted] = SetIds.try_emplace(Members, Sets.size());
    if (Inserted)
      Sets.push_back(std::move(Members));
    return It->second;
  }

  unsigned unite(unsigned Left, unsigned Right) {
    if (Left == Right || Right == 0)
      return Left;
    if (Left == 0)
      return Right;
    auto Key = std::minmax(Left, Right);
    if (auto It = Unions.find(Key); It != Unions.end())
      return It->second;
    std::vector<unsigned> Members;
    std::set_union(Sets[Left].begin(), Sets[Left].end(), Sets[Right].begin(),
                   Sets[Right].end(), std::back_inserter(Members));
    unsigned Set = intern(std::move(Members));
    Unions[Key] = Set;
    return Set;
  }

  unsigned without(unsigned Set, unsigned Name) {
    if (!contains(Set, Name))
      return Set;
    std::vector<unsigned> Members = Sets[Set];
    Members.erase(llvm::lower_bound(Members, Name));
    return intern(std::move(Members));
  }
};

/// validateVariableScopes for the terms of one module against one map of
/// free variables, visiting a shared term once for each set of binders in
/// scope at it. Every check is the reference one's: a visit checks the sort
/// of each bound occurrence and registers each free one, and the summaries
/// decide whether a free variable is named as a binder of its root. A root
/// that fails either is checked again by validateVariableScopes for the
/// reference's error. The visit registered each name new to the map with the
/// sort of its first occurrence in the root, as the reference does, so the
/// reference finds what it would have found without the visit.
class ScopeValidator {
public:
  ScopeValidator(BinderSummaries &Summaries,
                 std::map<std::string, LogicSort> &FreeVariables)
      : Summaries(Summaries), FreeVariables(FreeVariables) {}

  bool validate(const LogicExpr *Root, std::string &Error) {
    const bool Covered = Summaries.covers(Root);
    if (Covered && visit(Root, 0) &&
        !Summaries.meet(Summaries.bindersOf(Root),
                        Summaries.freeBindersOf(Root)))
      return true;
    const bool Valid = validateVariableScopes(Root, FreeVariables, Error);
    assert((!Covered || !Valid) &&
           "the summaries reject only what the reference rejects");
    return Valid;
  }

private:
  BinderSummaries &Summaries;
  std::map<std::string, LogicSort> &FreeVariables;
  llvm::DenseSet<std::pair<const LogicExpr *, unsigned>> Visited;

  bool visit(const LogicExpr *Expr, unsigned Bound) {
    if (!Expr)
      return false;
    if (Expr->K == LogicExpr::Forall || Expr->K == LogicExpr::Exists)
      Bound = Summaries.with(Bound, *Summaries.nameId(Expr->Binder));
    if (Visited.contains({Expr, Bound}))
      return true;
    if (Expr->K == LogicExpr::Var) {
      auto Id = Summaries.nameId(Expr->Name);
      if (Id && Summaries.contains(Bound, *Id)) {
        if (Expr->Sort.Kind != LogicSortKind::MathematicalInteger)
          return false;
      } else {
        auto [It, Inserted] = FreeVariables.emplace(Expr->Name, Expr->Sort);
        if (!Inserted && !equivalentVariableSort(It->second, Expr->Sort))
          return false;
      }
    }
    for (const auto &Child : Expr->Children)
      if (!visit(Child.get(), Bound))
        return false;
    Visited.insert({Expr, Bound});
    return true;
  }
};
} // namespace

static bool canCoerceLogicSort(const LogicSort &Source,
                               const LogicSort &Target) {
  if (Source.Kind == Target.Kind)
    return Source.Kind != LogicSortKind::BitVector ||
           (Source.BitWidth == Target.BitWidth &&
            Source.Signedness == Target.Signedness);
  return (Source.Kind == LogicSortKind::MathematicalInteger &&
          Target.Kind == LogicSortKind::BitVector) ||
         (Source.Kind == LogicSortKind::BitVector &&
          Target.Kind == LogicSortKind::MathematicalInteger);
}

static bool
validateLogicCalls(const LogicExpr *Expr,
                   const std::map<std::string, LogicFunctionDecl> &Functions,
                   std::string &Error,
                   llvm::DenseSet<const LogicExpr *> *Checked = nullptr);

static bool
validateLogicCall(const LogicExpr *Expr,
                  const std::map<std::string, LogicFunctionDecl> &Functions,
                  std::string &Error,
                  llvm::DenseSet<const LogicExpr *> *Checked) {
  if (!Expr)
    return false;
  for (const auto &Child : Expr->Children)
    if (!validateLogicCalls(Child.get(), Functions, Error, Checked))
      return false;
  if (Expr->K != LogicExpr::SpecCall)
    return true;
  auto It = Functions.find(Expr->SpecCallee);
  if (It == Functions.end()) {
    Error = "logical application has no owned declaration: " + Expr->SpecCallee;
    return false;
  }
  const LogicFunctionDecl &Function = It->second;
  if (Expr->Children.size() != Function.Parameters.size()) {
    Error = "logical application argument count mismatch: " + Expr->SpecCallee;
    return false;
  }
  for (unsigned I = 0; I < Expr->Children.size(); ++I)
    if (!canCoerceLogicSort(Expr->Children[I]->Sort,
                            Function.Parameters[I].Sort)) {
      Error = "logical application argument sort mismatch: " + Expr->SpecCallee;
      return false;
    }
  if (!canCoerceLogicSort(Function.ResultSort, Expr->Sort)) {
    Error = "logical application result sort mismatch: " + Expr->SpecCallee;
    return false;
  }
  return true;
}

/// With \p Checked, as validateLogicExpr with its set.
static bool
validateLogicCalls(const LogicExpr *Expr,
                   const std::map<std::string, LogicFunctionDecl> &Functions,
                   std::string &Error,
                   llvm::DenseSet<const LogicExpr *> *Checked) {
  if (Checked && Checked->contains(Expr))
    return true;
  if (!validateLogicCall(Expr, Functions, Error, Checked))
    return false;
  if (Checked)
    Checked->insert(Expr);
  return true;
}

static bool
validateDefinitionVariables(const LogicExpr *Expr,
                            const std::map<std::string, LogicSort> &Parameters,
                            std::set<std::string> Bound, std::string &Error) {
  if (!Expr)
    return false;
  if (Expr->K == LogicExpr::Var && !Bound.count(Expr->Name)) {
    auto It = Parameters.find(Expr->Name);
    if (It == Parameters.end()) {
      Error = "logical function definition has a free variable: " + Expr->Name;
      return false;
    }
    if (It->second.Kind != Expr->Sort.Kind ||
        (It->second.Kind != LogicSortKind::MathematicalInteger &&
         (It->second.BitWidth != Expr->Sort.BitWidth ||
          It->second.Signedness != Expr->Sort.Signedness))) {
      Error = "logical function parameter sort mismatch: " + Expr->Name;
      return false;
    }
  }
  if (Expr->K == LogicExpr::Forall || Expr->K == LogicExpr::Exists)
    Bound.insert(Expr->Binder);
  for (const auto &Child : Expr->Children)
    if (!validateDefinitionVariables(Child.get(), Parameters, Bound, Error))
      return false;
  return true;
}

/// With \p Seen, the features of a term in it are already in \p Features.
static void
collectRequiredFeatures(const LogicExpr *Expr, LogicFeatureSet &Features,
                        llvm::DenseSet<const LogicExpr *> *Seen = nullptr) {
  if (!Expr || (Seen && !Seen->insert(Expr).second))
    return;
  switch (Expr->Sort.Kind) {
  case LogicSortKind::MathematicalInteger:
    Features |= logicFeature(LogicFeature::MathematicalIntegers);
    break;
  case LogicSortKind::BitVector:
    Features |= logicFeature(LogicFeature::BitVectors);
    break;
  case LogicSortKind::Pointer:
    Features |= logicFeature(LogicFeature::MathematicalIntegers) |
                logicFeature(LogicFeature::Pointers);
    break;
  case LogicSortKind::Heap:
    Features |= logicFeature(LogicFeature::MathematicalIntegers) |
                logicFeature(LogicFeature::HeapArrays);
    break;
  case LogicSortKind::Seq:
  case LogicSortKind::Set:
  case LogicSortKind::Multiset:
  case LogicSortKind::Map:
    Features |= logicFeature(LogicFeature::MathematicalIntegers) |
                logicFeature(collectionFeature(Expr->Sort.Kind));
    break;
  case LogicSortKind::Invalid:
  case LogicSortKind::Bool:
    break;
  }
  if (Expr->K == VCExpr::Collection)
    for (const auto &Child : Expr->Children)
      if (Child->Sort.isCollection())
        Features |= logicFeature(collectionFeature(Child->Sort.Kind));
  if (Expr->K == VCExpr::Select || Expr->K == VCExpr::Store ||
      Expr->K == VCExpr::HeapFrame)
    Features |= logicFeature(LogicFeature::HeapArrays);
  if (Expr->K == VCExpr::Forall || Expr->K == VCExpr::Exists ||
      Expr->K == VCExpr::HeapFrame)
    Features |= logicFeature(LogicFeature::Quantifiers);
  if (Expr->K == VCExpr::SpecCall)
    Features |= logicFeature(LogicFeature::SpecFunctions);
  for (const auto &Child : Expr->Children)
    collectRequiredFeatures(Child.get(), Features, Seen);
}

class ObligationBuilder {
  std::string ResultVarName;
  std::string CurHeap;
  std::map<std::string, std::string> BoundVars;
  std::map<std::string, VIntMode> BoundVarModes;
  std::set<std::string> HeapVariables;
  unsigned QuantifierCounter = 0;
  std::string ConstructionError;

  std::unique_ptr<VCExpr> fail(std::string Message) {
    if (ConstructionError.empty())
      ConstructionError = std::move(Message);
    return std::make_unique<VCExpr>(VCExpr::False);
  }

  static VIntMode intModeOf(const VCExpr *E) {
    if (!E)
      return VIntMode::Machine;
    return E->Sort.Kind == LogicSortKind::BitVector ? VIntMode::Machine
                                                    : VIntMode::Math;
  }

  static VIntMode intModeOfVType(const VType &Ty) {
    if (Ty.Kind == VTypeKind::Int32 || Ty.Kind == VTypeKind::Int64)
      return Ty.IntMode;
    return VIntMode::Machine;
  }

  /// A quantifier binder or a collection value has no machine form, so a
  /// comparison with one is stated over the integers.
  bool liftsComparison(const VCExpr *Expr) const {
    if (!Expr)
      return false;
    if (isActiveBoundVariable(Expr) || Expr->K == VCExpr::Collection)
      return true;
    return std::any_of(Expr->Children.begin(), Expr->Children.end(),
                       [&](const LogicExprRef &Child) {
                         return liftsComparison(Child.get());
                       });
  }

  bool isActiveBoundVariable(const VCExpr *Expr) const {
    if (!Expr || Expr->K != VCExpr::Var)
      return false;
    return std::any_of(
        BoundVars.begin(), BoundVars.end(),
        [&](const auto &Entry) { return Entry.second == Expr->Name; });
  }

  /// The canonical numeral of \p Numeral reduced modulo 2^N into \p Sort.
  static std::string reducedNumeral(const std::string &Numeral,
                                    const LogicSort &Sort) {
    if (Numeral.empty())
      return Numeral;
    const unsigned Width = Sort.BitWidth ? Sort.BitWidth : 32;
    const unsigned ParseWidth = std::max<unsigned>(
        Width, 4 * static_cast<unsigned>(Numeral.size()) + 2);
    llvm::APInt Value(ParseWidth, Numeral, 10);
    llvm::SmallString<64> Buffer;
    Value.trunc(Width).toString(Buffer, 10,
                                Sort.Signedness == LogicSignedness::Signed);
    return std::string(Buffer);
  }

  std::unique_ptr<VCExpr> toMachineSort(std::unique_ptr<VCExpr> E,
                                        const LogicSort &TargetSort) {
    if (!E)
      return E;
    if (E->K == VCExpr::BvToInt && E->Children.size() == 1 && E->Children[0] &&
        E->Children[0]->Sort.Kind == LogicSortKind::BitVector)
      E = cloneLogicExpr(E->Children[0].get());
    if (E->Sort.Kind == LogicSortKind::BitVector) {
      if (E->Sort.BitWidth == TargetSort.BitWidth &&
          E->Sort.Signedness == TargetSort.Signedness)
        return E;
      auto Resize = std::make_unique<VCExpr>(VCExpr::BvResize);
      Resize->Sort = TargetSort;
      Resize->Loc = E->Loc;
      Resize->Children.push_back(std::move(E));
      return Resize;
    }
    // A mathematical integer literal has no representation of its own to
    // preserve, so retype it directly instead of emitting a runtime int2bv
    // conversion around a constant. Keeps `x + 1` as (bvadd x #x00000001).
    if (E->K == VCExpr::IntLit) {
      E->IntVal = reducedNumeral(E->IntVal, TargetSort);
      E->Sort = TargetSort;
      return E;
    }
    auto Converted = std::make_unique<VCExpr>(VCExpr::IntToBv);
    Converted->Sort = TargetSort;
    Converted->Loc = E->Loc;
    Converted->Children.push_back(std::move(E));
    return Converted;
  }

  /// Reduce a mathematical value modulo 2^N into \p TargetSort.
  std::unique_ptr<VCExpr> mathToMachine(std::unique_ptr<VCExpr> E,
                                        const LogicSort &TargetSort) {
    // Reduction modulo 2^N commutes with +, -, *, negation, and selection.
    const bool Mathematical =
        E->Sort.Kind == LogicSortKind::MathematicalInteger;
    switch (E->K) {
    case VCExpr::Add:
    case VCExpr::Sub:
    case VCExpr::Mul:
      if (!Mathematical)
        break;
      E->Children[0] =
          mathToMachine(cloneLogicExpr(E->Children[0].get()), TargetSort);
      E->Children[1] =
          mathToMachine(cloneLogicExpr(E->Children[1].get()), TargetSort);
      E->Sort = TargetSort;
      return E;
    case VCExpr::Neg:
      if (!Mathematical)
        break;
      E->Children[0] =
          mathToMachine(cloneLogicExpr(E->Children[0].get()), TargetSort);
      E->Sort = TargetSort;
      return E;
    case VCExpr::Ite:
      if (!Mathematical)
        break;
      E->Children[1] =
          mathToMachine(cloneLogicExpr(E->Children[1].get()), TargetSort);
      E->Children[2] =
          mathToMachine(cloneLogicExpr(E->Children[2].get()), TargetSort);
      E->Sort = TargetSort;
      return E;
    default:
      break;
    }
    return toMachineSort(std::move(E), TargetSort);
  }

  std::unique_ptr<VCExpr> toMode(std::unique_ptr<VCExpr> E, VIntMode Target) {
    if (!E)
      return E;
    if (E->Sort.Kind == LogicSortKind::Pointer)
      return E;
    if (intModeOf(E.get()) == Target)
      return E;
    if (Target == VIntMode::Math && E->K == VCExpr::IntToBv &&
        E->Children.size() == 1 && isActiveBoundVariable(E->Children[0].get()))
      return cloneLogicExpr(E->Children[0].get());
    if (Target == VIntMode::Machine) {
      const LogicSort TargetSort =
          LogicSort::bitVector(E->Sort.BitWidth ? E->Sort.BitWidth : 32,
                               E->Sort.Signedness != LogicSignedness::Unsigned);
      return mathToMachine(std::move(E), TargetSort);
    }
    auto N = std::make_unique<VCExpr>(
        Target == VIntMode::Machine ? VCExpr::IntToBv : VCExpr::BvToInt);
    N->Loc = E->Loc;
    N->Sort = Target == VIntMode::Machine
                  ? LogicSort::bitVector(
                        E->Sort.BitWidth ? E->Sort.BitWidth : 32,
                        E->Sort.Signedness != LogicSignedness::Unsigned)
                  : LogicSort::mathematicalInteger(
                        E->Sort.BitWidth ? E->Sort.BitWidth : 32,
                        E->Sort.Signedness != LogicSignedness::Unsigned);
    N->Children.push_back(std::move(E));
    return N;
  }

  std::pair<std::unique_ptr<VCExpr>, std::unique_ptr<VCExpr>>
  unifyIntModes(std::unique_ptr<VCExpr> L, std::unique_ptr<VCExpr> R) {
    VIntMode M = intModeOf(L.get());
    if (intModeOf(R.get()) == VIntMode::Math)
      M = VIntMode::Math;
    return {toMode(std::move(L), M), toMode(std::move(R), M)};
  }

  /// The terms a comparison is lowered to, apart from its operands, are the
  /// comparison \p At as written: they take its location and span.
  static std::unique_ptr<VCExpr> asWritten(std::unique_ptr<VCExpr> N,
                                           const VExpr *At) {
    if (At) {
      N->Loc = At->Loc;
      N->BeginLoc = At->BeginLoc;
      N->EndLoc = At->EndLoc;
    }
    return N;
  }

  std::unique_ptr<VCExpr>
  exactCrossModeEquality(VCExpr::Kind Kind, std::unique_ptr<VCExpr> Machine,
                         std::unique_ptr<VCExpr> Math, const VExpr *At) {
    const unsigned BitWidth = Machine->Sort.BitWidth;
    const bool IsSigned = Machine->Sort.Signedness == LogicSignedness::Signed;
    auto InRange = asWritten(
        vcAnd(asWritten(vcBinary(VCExpr::Ge, cloneLogicExpr(Math.get()),
                                 mathLimit(BitWidth, IsSigned, true)),
                        At),
              asWritten(vcBinary(VCExpr::Le, cloneLogicExpr(Math.get()),
                                 mathLimit(BitWidth, IsSigned, false)),
                        At)),
        At);

    const LogicSort MachineSort = Machine->Sort;
    auto Converted = mathToMachine(std::move(Math), MachineSort);
    auto Exact = asWritten(
        vcAnd(std::move(InRange),
              asWritten(vcBinary(VCExpr::Eq, std::move(Machine),
                                 std::move(Converted)),
                        At)),
        At);
    if (Kind == VCExpr::Eq)
      return Exact;
    return asWritten(vcNot(std::move(Exact)), At);
  }

  /// `Machine Kind Math` without lifting the machine operand: a mathematical
  /// value outside the machine range decides the comparison, and one inside
  /// it is compared as a machine value.
  std::unique_ptr<VCExpr> exactCrossModeOrder(VCExpr::Kind Kind,
                                              std::unique_ptr<VCExpr> Machine,
                                              std::unique_ptr<VCExpr> Math,
                                              const VExpr *At) {
    const unsigned BitWidth = Machine->Sort.BitWidth;
    const bool IsSigned = Machine->Sort.Signedness == LogicSignedness::Signed;
    const bool BelowMax = Kind == VCExpr::Lt || Kind == VCExpr::Le;
    auto Outside = asWritten(
        BelowMax ? vcBinary(VCExpr::Gt, cloneLogicExpr(Math.get()),
                            mathLimit(BitWidth, IsSigned, false))
                 : vcBinary(VCExpr::Lt, cloneLogicExpr(Math.get()),
                            mathLimit(BitWidth, IsSigned, true)),
        At);
    auto InRange = asWritten(
        vcAnd(asWritten(vcBinary(VCExpr::Ge, cloneLogicExpr(Math.get()),
                                 mathLimit(BitWidth, IsSigned, true)),
                        At),
              asWritten(vcBinary(VCExpr::Le, cloneLogicExpr(Math.get()),
                                 mathLimit(BitWidth, IsSigned, false)),
                        At)),
        At);
    const LogicSort MachineSort = Machine->Sort;
    auto Converted = mathToMachine(std::move(Math), MachineSort);
    return asWritten(
        vcOr(std::move(Outside),
             asWritten(vcAnd(std::move(InRange),
                             asWritten(vcBinary(Kind, std::move(Machine),
                                                std::move(Converted)),
                                       At)),
                       At)),
        At);
  }

  std::unique_ptr<VCExpr> fromBin(VBinOp Op, std::unique_ptr<VCExpr> L,
                                  std::unique_ptr<VCExpr> R,
                                  const VExpr *At = nullptr) {
    VCExpr::Kind K = VCExpr::Eq;
    switch (Op) {
    case VBinOp::Add:
      K = VCExpr::Add;
      break;
    case VBinOp::Sub:
      K = VCExpr::Sub;
      break;
    case VBinOp::Mul:
      K = VCExpr::Mul;
      break;
    case VBinOp::Div:
      K = VCExpr::Div;
      break;
    case VBinOp::Rem:
      K = VCExpr::Rem;
      break;
    case VBinOp::BitAnd:
      K = VCExpr::BitAnd;
      break;
    case VBinOp::BitOr:
      K = VCExpr::BitOr;
      break;
    case VBinOp::BitXor:
      K = VCExpr::BitXor;
      break;
    case VBinOp::Shl:
      K = VCExpr::Shl;
      break;
    case VBinOp::Shr:
      K = VCExpr::Shr;
      break;
    case VBinOp::Lt:
      K = VCExpr::Lt;
      break;
    case VBinOp::Le:
      K = VCExpr::Le;
      break;
    case VBinOp::Gt:
      K = VCExpr::Gt;
      break;
    case VBinOp::Ge:
      K = VCExpr::Ge;
      break;
    case VBinOp::Eq:
      K = VCExpr::Eq;
      break;
    case VBinOp::Ne:
      K = VCExpr::Ne;
      break;
    case VBinOp::And:
      K = VCExpr::And;
      break;
    case VBinOp::Or:
      K = VCExpr::Or;
      break;
    }
    const bool HasHeap = L->Sort.Kind == LogicSortKind::Heap ||
                         R->Sort.Kind == LogicSortKind::Heap ||
                         L->Sort.isCollection() || R->Sort.isCollection();
    if (HasHeap) {
      if ((K != VCExpr::Eq && K != VCExpr::Ne) ||
          L->Sort.Kind != R->Sort.Kind)
        return fail("unsupported operation involving a heap or collection "
                    "value");
      auto N = std::make_unique<VCExpr>(K);
      setBoolSort(*N);
      N->Loc = L->Loc;
      N->Children.push_back(std::move(L));
      N->Children.push_back(std::move(R));
      return N;
    }

    bool HasPointer = L->Sort.Kind == LogicSortKind::Pointer ||
                      R->Sort.Kind == LogicSortKind::Pointer;
    bool HasBoolean = L->Sort.Kind == LogicSortKind::Bool ||
                      R->Sort.Kind == LogicSortKind::Bool;
    // A machine numeral compared with a mathematical value is read as the
    // value it denotes.
    if (!HasPointer && !HasBoolean && L->Sort.Kind != R->Sort.Kind)
      for (std::unique_ptr<VCExpr> *Side : {&L, &R})
        if ((*Side)->K == VCExpr::IntLit &&
            (*Side)->Sort.Kind == LogicSortKind::BitVector)
          (*Side)->Sort = LogicSort::mathematicalInteger(
              (*Side)->Sort.BitWidth,
              (*Side)->Sort.Signedness != LogicSignedness::Unsigned);
    // Under a quantifier, lifting keeps the binder out of int2bv; with a
    // collection, it keeps out-of-range lengths and elements out of the
    // search.
    if ((K == VCExpr::Eq || K == VCExpr::Ne) && !HasPointer && !HasBoolean &&
        L->Sort.Kind != R->Sort.Kind) {
      if (L->Sort.Kind == LogicSortKind::BitVector &&
          R->Sort.Kind == LogicSortKind::MathematicalInteger &&
          !liftsComparison(R.get()))
        return exactCrossModeEquality(K, std::move(L), std::move(R), At);
      if (R->Sort.Kind == LogicSortKind::BitVector &&
          L->Sort.Kind == LogicSortKind::MathematicalInteger &&
          !liftsComparison(L.get()))
        return exactCrossModeEquality(K, std::move(R), std::move(L), At);
    }
    const bool IsOrder = K == VCExpr::Lt || K == VCExpr::Le ||
                         K == VCExpr::Gt || K == VCExpr::Ge;
    if (IsOrder && L->Sort.Kind == LogicSortKind::BitVector &&
        R->Sort.Kind == LogicSortKind::MathematicalInteger &&
        !liftsComparison(R.get()))
      return exactCrossModeOrder(K, std::move(L), std::move(R), At);
    if (IsOrder && L->Sort.Kind == LogicSortKind::MathematicalInteger &&
        R->Sort.Kind == LogicSortKind::BitVector &&
        !liftsComparison(L.get())) {
      const VCExpr::Kind Flipped = K == VCExpr::Lt   ? VCExpr::Gt
                                   : K == VCExpr::Le ? VCExpr::Ge
                                   : K == VCExpr::Gt ? VCExpr::Lt
                                                     : VCExpr::Le;
      return exactCrossModeOrder(Flipped, std::move(R), std::move(L), At);
    }
    std::pair<std::unique_ptr<VCExpr>, std::unique_ptr<VCExpr>> Unified;
    if (K == VCExpr::Shl || K == VCExpr::Shr) {
      L = toMode(std::move(L), VIntMode::Machine);
      R = toMode(std::move(R), VIntMode::Machine);
      if (R->Sort.BitWidth != L->Sort.BitWidth) {
        auto Resize = std::make_unique<VCExpr>(VCExpr::BvResize);
        Resize->Sort = LogicSort::bitVector(
            L->Sort.BitWidth, R->Sort.Signedness == LogicSignedness::Signed);
        Resize->Loc = R->Loc;
        Resize->Children.push_back(std::move(R));
        R = std::move(Resize);
      }
      Unified = std::make_pair(std::move(L), std::move(R));
    } else {
      Unified = HasPointer
                    ? std::make_pair(toMode(std::move(L), VIntMode::Math),
                                     toMode(std::move(R), VIntMode::Math))
                : HasBoolean ? std::make_pair(std::move(L), std::move(R))
                             : unifyIntModes(std::move(L), std::move(R));
    }
    auto N = std::make_unique<VCExpr>(K);
    if (K == VCExpr::Eq || K == VCExpr::Ne || K == VCExpr::Lt ||
        K == VCExpr::Le || K == VCExpr::Gt || K == VCExpr::Ge ||
        K == VCExpr::And || K == VCExpr::Or)
      N->Sort = LogicSort::boolSort();
    else
      N->Sort = Unified.first->Sort;
    N->Loc = Unified.first->Loc;
    N->Children.push_back(std::move(Unified.first));
    N->Children.push_back(std::move(Unified.second));
    return N;
  }

  /// A mathematical operand (a quantifier binder) has no bit-vector form, so
  /// state the check directly: the exact result fits the checked type.
  std::unique_ptr<VCExpr> exactNoOverflow(const VOverflowCheckExpr *O,
                                          std::unique_ptr<VCExpr> Lhs,
                                          std::unique_ptr<VCExpr> Rhs) {
    const unsigned Width = O->Lhs->Ty.BitWidth;
    if (Width == 0)
      return fail("overflow check has an unsized operand");
    Lhs = toMode(std::move(Lhs), VIntMode::Math);
    if (Rhs)
      Rhs = toMode(std::move(Rhs), VIntMode::Math);
    const LogicSort MathSort = LogicSort::mathematicalInteger(Width, true);
    auto arithmetic = [&](VCExpr::Kind Kind) {
      auto N = std::make_unique<VCExpr>(Kind);
      N->Sort = MathSort;
      N->Loc = O->Loc;
      N->Children.push_back(std::move(Lhs));
      if (Rhs)
        N->Children.push_back(std::move(Rhs));
      return N;
    };
    if (O->Op == VOverflowOp::SDiv) {
      auto IsMin =
          vcBinary(VCExpr::Eq, std::move(Lhs), mathLimit(Width, true, true));
      auto MinusOne = std::make_unique<VCExpr>(VCExpr::IntLit);
      MinusOne->IntVal = "-1";
      MinusOne->Sort = MathSort;
      auto IsMinusOne =
          vcBinary(VCExpr::Eq, std::move(Rhs), std::move(MinusOne));
      return vcNot(vcAnd(std::move(IsMin), std::move(IsMinusOne)));
    }
    std::unique_ptr<VCExpr> Exact;
    switch (O->Op) {
    case VOverflowOp::Add:
      Exact = arithmetic(VCExpr::Add);
      break;
    case VOverflowOp::Sub:
      Exact = arithmetic(VCExpr::Sub);
      break;
    case VOverflowOp::Mul:
      Exact = arithmetic(VCExpr::Mul);
      break;
    case VOverflowOp::Neg:
      Exact = arithmetic(VCExpr::Neg);
      break;
    case VOverflowOp::SDiv:
      break;
    }
    auto AboveMinimum = vcBinary(VCExpr::Ge, cloneLogicExpr(Exact.get()),
                                 mathLimit(Width, true, true));
    auto BelowMaximum =
        vcBinary(VCExpr::Le, std::move(Exact), mathLimit(Width, true, false));
    return vcAnd(std::move(AboveMinimum), std::move(BelowMaximum));
  }

  /// An operation of cppverify.h on its lowered operands; integers are read
  /// mathematically.
  std::unique_ptr<VCExpr> fromCollection(const VSpecCallExpr *C) {
    const llvm::StringRef Name =
        llvm::StringRef(C->CalleeIdentity).drop_front(strlen("__cppverify."));
    std::optional<LogicCollectionOp> Op;
    for (unsigned I = 0;
         I <= static_cast<unsigned>(LogicCollectionOp::MapGet); ++I)
      if (Name == logicCollectionOpName(static_cast<LogicCollectionOp>(I)))
        Op = static_cast<LogicCollectionOp>(I);
    if (!Op)
      return fail("unknown collection operation " + Name.str());
    auto N = std::make_unique<VCExpr>(VCExpr::Collection);
    N->CollectionOp = *Op;
    N->Loc = C->Loc;
    N->Sort = logicSortFor(C->Ty.Kind, C->Ty.IntMode, C->Ty.BitWidth,
                           C->Ty.IsSigned);
    for (const auto &A : C->Args) {
      auto Arg = fromVExpr(A.get());
      if (!Arg)
        return nullptr;
      if (Arg->Sort.Kind == LogicSortKind::BitVector)
        Arg = toMode(std::move(Arg), VIntMode::Math);
      N->Children.push_back(std::move(Arg));
    }
    return N;
  }

  /// Quantifiers whose bodies are being lowered, innermost last, and the
  /// trigger terms found for each.
  struct OpenQuantifier {
    std::string Binder;
    std::vector<std::unique_ptr<VCExpr>> Patterns;
  };
  std::vector<OpenQuantifier> OpenQuantifiers;

  static bool mentionsName(const VCExpr *E, const std::string &Name) {
    if (!E)
      return false;
    if (E->K == VCExpr::Var && E->Name == Name)
      return true;
    for (const auto &Child : E->Children)
      if (mentionsName(Child.get(), Name))
        return true;
    return false;
  }

  /// A trigger belongs to the innermost quantifier whose binder it mentions.
  void recordTrigger(const VCExpr &Term) {
    if (Term.K != VCExpr::Select && Term.K != VCExpr::SpecCall &&
        !isCollectionRead(Term))
      return;
    for (auto It = OpenQuantifiers.rbegin(); It != OpenQuantifiers.rend(); ++It)
      if (mentionsName(&Term, It->Binder)) {
        It->Patterns.push_back(cloneLogicExpr(&Term));
        return;
      }
  }

  std::unique_ptr<VCExpr> fromQuant(const VQuantifiedExpr *Q, bool IsForall) {
    auto N =
        std::make_unique<VCExpr>(IsForall ? VCExpr::Forall : VCExpr::Exists);
    setBoolSort(*N);
    N->Loc = Q->Loc;
    N->Binder =
        "__quant_" + std::to_string(QuantifierCounter++) + "_" + Q->Binder;
    // An unbounded quantifier has its body as its only child.
    if (Q->Lo) {
      N->Children.push_back(toMode(fromVExpr(Q->Lo.get()), VIntMode::Math));
      N->Children.push_back(toMode(fromVExpr(Q->Hi.get()), VIntMode::Math));
    }
    // Quantified machine integers range over the corresponding mathematical
    // interval and are converted back to their bit-vector type at machine
    // operations. This is equivalent within the typed bounds and keeps array
    // indices in Z3's native integer sort instead of mixing quantified
    // bit-vectors with integer-addressed heaps.

    auto Previous = BoundVars.find(Q->Binder);
    std::string PreviousName;
    bool HadPrevious = Previous != BoundVars.end();
    if (HadPrevious)
      PreviousName = Previous->second;
    auto PreviousMode = BoundVarModes.find(Q->Binder);
    bool HadPreviousMode = PreviousMode != BoundVarModes.end();
    VIntMode SavedMode =
        HadPreviousMode ? PreviousMode->second : VIntMode::Machine;
    BoundVars[Q->Binder] = N->Binder;
    BoundVarModes[Q->Binder] = Q->BinderType.IntMode;
    OpenQuantifiers.push_back({N->Binder, {}});
    auto Body = fromVExpr(Q->Body.get());
    if (Q->BinderType.IntMode == VIntMode::Machine &&
        !containsHeapSelect(Body.get())) {
      BoundVarModes[Q->Binder] = VIntMode::Math;
      OpenQuantifiers.back().Patterns.clear();
      Body = fromVExpr(Q->Body.get());
    }
    for (auto &Pattern : OpenQuantifiers.back().Patterns)
      N->Patterns.push_back(std::move(Pattern));
    OpenQuantifiers.pop_back();
    N->Children.push_back(std::move(Body));
    if (HadPrevious)
      BoundVars[Q->Binder] = std::move(PreviousName);
    else
      BoundVars.erase(Q->Binder);
    if (HadPreviousMode)
      BoundVarModes[Q->Binder] = SavedMode;
    else
      BoundVarModes.erase(Q->Binder);
    return N;
  }

  VIntMode CallerIntMode = VIntMode::Machine;
  bool ForceCallerIntMode = false;
  /// The specs, whose integer modes their applications' arguments take.
  const FunctionMap *Functions = nullptr;

  const VFunction *specFunction(const std::string &Identity) const {
    if (!Functions)
      return nullptr;
    if (auto It = Functions->find(Identity);
        It != Functions->end() && It->second)
      return It->second;
    for (const auto &[Key, Function] : *Functions)
      if (Function && Function->Identity == Identity)
        return Function;
    return nullptr;
  }

public:
  ObligationBuilder(std::string ResultVar, std::string Heap,
                    VIntMode CallerMode,
                    std::set<std::string> HeapVariables = {},
                    bool ForceCallerMode = false,
                    const FunctionMap *Functions = nullptr)
      : ResultVarName(std::move(ResultVar)), CurHeap(std::move(Heap)),
        HeapVariables(std::move(HeapVariables)), CallerIntMode(CallerMode),
        ForceCallerIntMode(ForceCallerMode), Functions(Functions) {}

  std::unique_ptr<VCExpr> fromVExpr(const VExpr *E) {
    auto Result = fromVExprImpl(E);
    if (Result && E) {
      Result->BeginLoc = E->BeginLoc;
      Result->EndLoc = E->EndLoc;
    }
    return Result;
  }

  std::unique_ptr<VCExpr> fromVExprImpl(const VExpr *E) {
    if (!E)
      return fail("null VCR expression in obligation lowering");
    switch (E->K) {
    case VExpr::Literal: {
      const auto *L = static_cast<const VLiteralExpr *>(E);
      if (L->Ty.Kind == VTypeKind::Bool) {
        auto N = std::make_unique<VCExpr>(VCExpr::BoolLit);
        N->BoolVal = L->Value != "0";
        N->Loc = L->Loc;
        setBoolSort(*N);
        return N;
      }
      auto N = std::make_unique<VCExpr>(VCExpr::IntLit);
      N->IntVal = L->Value;
      N->Loc = L->Loc;
      N->Sort = logicSortFor(L->Ty.Kind,
                             ForceCallerIntMode ? CallerIntMode
                                                : intModeOfVType(L->Ty),
                             L->Ty.BitWidth, L->Ty.IsSigned);
      return N;
    }
    case VExpr::Var: {
      const auto *Variable = static_cast<const VVarExpr *>(E);
      const std::string &Name = Variable->Name;
      auto N = std::make_unique<VCExpr>(VCExpr::Var);
      auto Bound = BoundVars.find(Name);
      N->Name = Bound == BoundVars.end() ? Name : Bound->second;
      N->Loc = E->Loc;
      if (Bound != BoundVars.end()) {
        N->Sort = LogicSort::mathematicalInteger(Variable->Ty.BitWidth,
                                                 Variable->Ty.IsSigned);
        // A quantified pointer ranges over the addresses, which are the
        // integers.
        if (Variable->Ty.Kind == VTypeKind::Ptr) {
          N->Sort = LogicSort::mathematicalInteger(64, false);
          auto Null = std::make_unique<VCExpr>(VCExpr::IntLit);
          Null->Sort = LogicSort::pointer();
          Null->Loc = E->Loc;
          auto Address = std::make_unique<VCExpr>(VCExpr::Add);
          Address->Sort = LogicSort::pointer();
          Address->Loc = E->Loc;
          Address->Children.push_back(std::move(Null));
          Address->Children.push_back(std::move(N));
          return Address;
        }
        if (BoundVarModes.at(Name) == VIntMode::Machine)
          return toMode(std::move(N), VIntMode::Machine);
      } else if (HeapVariables.count(N->Name)) {
        setHeapSort(*N);
      } else {
        N->Sort = logicSortFor(
            Variable->Ty.Kind,
            ForceCallerIntMode ? CallerIntMode : intModeOfVType(Variable->Ty),
            Variable->Ty.BitWidth, Variable->Ty.IsSigned);
      }
      return N;
    }
    case VExpr::BinOp: {
      const auto *B = static_cast<const VBinOpExpr *>(E);
      // The left operand is lowered first, so binders are numbered in source
      // order whatever the compiler's order of argument evaluation.
      auto Lhs = fromVExpr(B->Lhs.get());
      auto Rhs = fromVExpr(B->Rhs.get());
      auto N = fromBin(B->Op, std::move(Lhs), std::move(Rhs), B);
      N->Loc = B->Loc;
      return N;
    }
    case VExpr::UnaryOp: {
      const auto *U = static_cast<const VUnaryOpExpr *>(E);
      if (U->Op == VUnaryOp::Neg) {
        auto N = std::make_unique<VCExpr>(VCExpr::Neg);
        N->Children.push_back(fromVExpr(U->Operand.get()));
        N->Sort = N->Children[0]->Sort;
        N->Loc = U->Loc;
        return N;
      }
      if (U->Op == VUnaryOp::BitNot) {
        auto N = std::make_unique<VCExpr>(VCExpr::BitNot);
        N->Children.push_back(fromVExpr(U->Operand.get()));
        N->Sort = N->Children[0]->Sort;
        N->Loc = U->Loc;
        return N;
      }
      if (U->Op == VUnaryOp::ValidPtr) {
        if (!U->AllocationHeapVar.empty() && !U->LivenessHeapVar.empty()) {
          auto Owner = std::make_unique<VLoadExpr>(cloneVExpr(U->Operand.get()),
                                                   VType::makePtr(), U->Loc,
                                                   U->AllocationHeapVar);
          std::unique_ptr<VExpr> HasOwner;
          auto Provenance = pointerProvenance(U->Operand.get());
          std::unique_ptr<VExpr> NonzeroProvenance;
          if (Provenance) {
            NonzeroProvenance = std::make_unique<VBinOpExpr>(
                VBinOp::Ne, cloneVExpr(Provenance.get()),
                std::make_unique<VLiteralExpr>(0, VType::makePtr(), U->Loc),
                VType::makeBool(), U->Loc);
            HasOwner = std::make_unique<VBinOpExpr>(
                VBinOp::Eq, cloneVExpr(Owner.get()), std::move(Provenance),
                VType::makeBool(), U->Loc);
          } else {
            HasOwner = std::make_unique<VBinOpExpr>(
                VBinOp::Ne, cloneVExpr(Owner.get()),
                std::make_unique<VLiteralExpr>(0, VType::makePtr(), U->Loc),
                VType::makeBool(), U->Loc);
          }
          auto Live = std::make_unique<VLoadExpr>(
              std::move(Owner), VType::makeBool(), U->Loc, U->LivenessHeapVar);
          auto Valid = std::make_unique<VBinOpExpr>(
              VBinOp::And, std::move(HasOwner), std::move(Live),
              VType::makeBool(), U->Loc);
          if (NonzeroProvenance)
            Valid = std::make_unique<VBinOpExpr>(
                VBinOp::And, std::move(NonzeroProvenance), std::move(Valid),
                VType::makeBool(), U->Loc);
          return fromVExpr(Valid.get());
        }
        auto N = std::make_unique<VCExpr>(VCExpr::ValidPtr);
        N->Children.push_back(fromVExpr(U->Operand.get()));
        N->Loc = U->Loc;
        setBoolSort(*N);
        return N;
      }
      if (U->Op == VUnaryOp::InitializedPtr) {
        if (U->InitializationHeapVar.empty()) {
          auto N = std::make_unique<VCExpr>(VCExpr::BoolLit);
          N->BoolVal = false;
          N->Loc = U->Loc;
          setBoolSort(*N);
          return N;
        }
        VLoadExpr Initialized(cloneVExpr(U->Operand.get()), VType::makeBool(),
                              U->Loc, U->InitializationHeapVar);
        return fromVExpr(&Initialized);
      }
      return vcNot(fromVExpr(U->Operand.get()));
    }
    case VExpr::Conditional: {
      const auto *C = static_cast<const VConditionalExpr *>(E);
      auto N = std::make_unique<VCExpr>(VCExpr::Ite);
      N->Children.push_back(fromVExpr(C->Cond.get()));
      N->Children.push_back(fromVExpr(C->Then.get()));
      N->Children.push_back(fromVExpr(C->Else.get()));
      N->Loc = C->Loc;
      if (!N->Children[0] || !N->Children[1] || !N->Children[2])
        return fail("conditional operand failed to lower");
      // As for binary operators, a mathematical branch makes the result
      // mathematical.
      auto IsInteger = [](const LogicSort &Sort) {
        return Sort.Kind == LogicSortKind::BitVector ||
               Sort.Kind == LogicSortKind::MathematicalInteger;
      };
      if (IsInteger(N->Children[1]->Sort) && IsInteger(N->Children[2]->Sort) &&
          N->Children[1]->Sort.Kind != N->Children[2]->Sort.Kind) {
        auto Unified = unifyIntModes(cloneLogicExpr(N->Children[1].get()),
                                     cloneLogicExpr(N->Children[2].get()));
        N->Children[1] = std::move(Unified.first);
        N->Children[2] = std::move(Unified.second);
      }
      if (N->Children[1]->Sort.Kind == LogicSortKind::Heap &&
          N->Children[2]->Sort.Kind == LogicSortKind::Heap)
        setHeapSort(*N);
      else
        N->Sort = N->Children[1]->Sort;
      return N;
    }
    case VExpr::Result: {
      auto N = std::make_unique<VCExpr>(VCExpr::Var);
      N->Name = ResultVarName.empty() ? "__result_0" : ResultVarName;
      N->Loc = E->Loc;
      N->Sort = logicSortFor(E->Ty.Kind, intModeOfVType(E->Ty), E->Ty.BitWidth,
                             E->Ty.IsSigned);
      return N;
    }
    case VExpr::Old:
      return fromVExpr(static_cast<const VOldExpr *>(E)->Inner.get());
    case VExpr::Cast: {
      const auto *C = static_cast<const VCastExpr *>(E);
      auto Inner = fromVExpr(C->Inner.get());
      if (!Inner)
        return nullptr;
      if (C->IsTrigger) {
        recordTrigger(*Inner);
        return Inner;
      }
      if (C->Ty.Kind == VTypeKind::Bool && C->FromTy.Kind != VTypeKind::Bool) {
        auto Zero = std::make_unique<VCExpr>(VCExpr::IntLit);
        Zero->Sort = logicSortFor(C->FromTy.Kind, intModeOfVType(C->FromTy),
                                  C->FromTy.BitWidth, C->FromTy.IsSigned);
        Zero->Loc = C->Loc;
        auto N = std::make_unique<VCExpr>(VCExpr::Ne);
        setBoolSort(*N);
        N->Loc = C->Loc;
        N->Children.push_back(std::move(Inner));
        N->Children.push_back(std::move(Zero));
        return N;
      }
      if (C->FromTy.Kind == VTypeKind::Bool && C->Ty.Kind != VTypeKind::Bool) {
        auto One = std::make_unique<VCExpr>(VCExpr::IntLit);
        One->IntVal = "1";
        One->Sort = logicSortFor(C->Ty.Kind, intModeOfVType(C->Ty),
                                 C->Ty.BitWidth, C->Ty.IsSigned);
        One->Loc = C->Loc;
        auto Zero = std::make_unique<VCExpr>(VCExpr::IntLit);
        Zero->Sort = One->Sort;
        Zero->Loc = C->Loc;
        auto N = std::make_unique<VCExpr>(VCExpr::Ite);
        N->Sort = One->Sort;
        N->Loc = C->Loc;
        N->Children.push_back(std::move(Inner));
        N->Children.push_back(std::move(One));
        N->Children.push_back(std::move(Zero));
        return N;
      }
      if (C->FromTy.Kind == VTypeKind::Ptr &&
          (C->Ty.Kind == VTypeKind::Int32 || C->Ty.Kind == VTypeKind::Int64)) {
        if (C->Ty.IntMode == VIntMode::Machine) {
          auto N = std::make_unique<VCExpr>(VCExpr::IntToBv);
          N->Sort = LogicSort::bitVector(C->Ty.BitWidth, C->Ty.IsSigned);
          N->Loc = C->Loc;
          N->Children.push_back(std::move(Inner));
          return N;
        }
        Inner->Sort =
            LogicSort::mathematicalInteger(C->Ty.BitWidth, C->Ty.IsSigned);
        Inner->Loc = C->Loc;
        return Inner;
      }
      VIntMode TargetMode = intModeOfVType(C->Ty);
      const LogicSort TargetSort =
          logicSortFor(C->Ty.Kind, TargetMode, C->Ty.BitWidth, C->Ty.IsSigned);
      // The source width of a mathematical value is not a representation, so
      // it is reduced once, directly into the destination type.
      if (TargetMode == VIntMode::Machine &&
          Inner->Sort.Kind == LogicSortKind::MathematicalInteger)
        Inner = mathToMachine(std::move(Inner), TargetSort);
      else
        Inner = toMode(std::move(Inner), TargetMode);
      if (TargetMode == VIntMode::Machine &&
          (Inner->Sort.BitWidth != C->Ty.BitWidth ||
           Inner->Sort.Signedness != TargetSort.Signedness)) {
        auto Resize = std::make_unique<VCExpr>(VCExpr::BvResize);
        Resize->Sort = TargetSort;
        Resize->Loc = C->Loc;
        Resize->Children.push_back(std::move(Inner));
        Inner = std::move(Resize);
      }
      Inner->Sort = TargetSort;
      Inner->Loc = C->Loc;
      return Inner;
    }
    case VExpr::Load: {
      const auto *L = static_cast<const VLoadExpr *>(E);
      std::string Heap = L->HeapVar.empty() ? CurHeap : L->HeapVar;
      auto N = std::make_unique<VCExpr>(VCExpr::Select);
      // Memory holds machine objects, also when a spec body reads them.
      N->Sort = logicSortFor(L->Ty.Kind, VIntMode::Machine, L->Ty.BitWidth,
                             L->Ty.IsSigned);
      N->Loc = L->Loc;
      auto H = std::make_unique<VCExpr>(VCExpr::Var);
      H->Name = Heap;
      H->Loc = L->Loc;
      setHeapSort(*H);
      N->Children.push_back(std::move(H));
      N->Children.push_back(fromVExpr(L->Ptr.get()));
      // A spec body reads the exact value.
      if (L->Ty.isInt() && L->Ty.IntMode == VIntMode::Math)
        return toMode(std::move(N), VIntMode::Math);
      return N;
    }
    case VExpr::Forall:
      return fromQuant(static_cast<const VQuantifiedExpr *>(E), true);
    case VExpr::Exists:
      return fromQuant(static_cast<const VQuantifiedExpr *>(E), false);
    case VExpr::HeapStore: {
      const auto *H = static_cast<const VHeapStoreExpr *>(E);
      auto N = std::make_unique<VCExpr>(VCExpr::Store);
      N->Loc = H->Loc;
      setBoolSort(*N);
      auto Before = std::make_unique<VCExpr>(VCExpr::Var);
      Before->Name = H->HeapBefore;
      Before->Loc = H->Loc;
      setHeapSort(*Before);
      auto After = std::make_unique<VCExpr>(VCExpr::Var);
      After->Name = H->HeapAfter;
      After->Loc = H->Loc;
      setHeapSort(*After);
      N->Children.push_back(std::move(Before));
      N->Children.push_back(fromVExpr(H->Ptr.get()));
      N->Children.push_back(fromVExpr(H->Val.get()));
      N->Children.push_back(std::move(After));
      return N;
    }
    case VExpr::HeapFrame: {
      const auto *H = static_cast<const VHeapFrameExpr *>(E);
      auto N = std::make_unique<VCExpr>(VCExpr::HeapFrame);
      N->Loc = H->Loc;
      setBoolSort(*N);
      for (const std::string *Name : {&H->HeapBefore, &H->HeapAfter}) {
        auto Heap = std::make_unique<VCExpr>(VCExpr::Var);
        Heap->Name = *Name;
        Heap->Loc = H->Loc;
        setHeapSort(*Heap);
        N->Children.push_back(std::move(Heap));
      }
      for (const auto &[Lo, Hi] : H->Regions) {
        N->Children.push_back(fromVExpr(Lo.get()));
        N->Children.push_back(fromVExpr(Hi.get()));
      }
      return N;
    }
    case VExpr::FieldAccess: {
      const auto *F = static_cast<const VFieldAccessExpr *>(E);
      auto N = std::make_unique<VCExpr>(VCExpr::Var);
      N->Name = fieldVarName(F);
      N->Sort = F->Base->K == VExpr::Var || F->Base->K == VExpr::Result
                    ? logicSortFor(F->Ty.Kind, intModeOfVType(F->Ty),
                                   F->Ty.BitWidth, F->Ty.IsSigned)
                    : LogicSort();
      N->Loc = F->Loc;
      return N;
    }
    case VExpr::SpecCall: {
      const auto *C = static_cast<const VSpecCallExpr *>(E);
      if (llvm::StringRef(C->CalleeIdentity).starts_with("__cppverify."))
        return fromCollection(C);
      auto N = std::make_unique<VCExpr>(VCExpr::SpecCall);
      N->SpecCallee = C->CalleeIdentity;
      N->Sort = logicSortFor(C->Ty.Kind, C->Ty.IntMode, C->Ty.BitWidth,
                             C->Ty.IsSigned);
      N->Loc = C->Loc;
      if (C->ReadsHeap) {
        auto H = std::make_unique<VCExpr>(VCExpr::Var);
        H->Name = C->HeapVar.empty() ? CurHeap : C->HeapVar;
        H->Loc = C->Loc;
        setHeapSort(*H);
        N->Children.push_back(std::move(H));
      }
      // An argument takes the mode of the callee's parameters, mathematical
      // for an explicit spec: the call's type is only its result's, and a
      // bool result has none.
      const VFunction *Callee = specFunction(C->CalleeIdentity);
      const VIntMode ArgumentMode = Callee ? Callee->IntMode : C->Ty.IntMode;
      for (const auto &A : C->Args) {
        auto Arg = fromVExpr(A.get());
        if (Arg && (Arg->Sort.Kind == LogicSortKind::BitVector ||
                    Arg->Sort.Kind == LogicSortKind::MathematicalInteger))
          Arg = toMode(std::move(Arg), ArgumentMode);
        N->Children.push_back(std::move(Arg));
      }
      return N;
    }
    case VExpr::OverflowCheck: {
      const auto *O = static_cast<const VOverflowCheckExpr *>(E);
      auto Lhs = fromVExpr(O->Lhs.get());
      auto Rhs = O->Rhs ? fromVExpr(O->Rhs.get()) : nullptr;
      if (!Lhs || (O->Rhs && !Rhs))
        return fail("overflow check operand failed to lower");
      if (Lhs->Sort.Kind != LogicSortKind::BitVector ||
          (Rhs && Rhs->Sort.Kind != LogicSortKind::BitVector))
        return exactNoOverflow(O, std::move(Lhs), std::move(Rhs));
      auto N = std::make_unique<VCExpr>(VCExpr::NoOverflow);
      setBoolSort(*N);
      N->Loc = O->Loc;
      N->OverflowOp = logicOverflowOp(O->Op);
      N->Children.push_back(std::move(Lhs));
      if (Rhs)
        N->Children.push_back(std::move(Rhs));
      return N;
    }
    // Its requirement is checked where it is evaluated; its value is true.
    case VExpr::Require: {
      auto N = std::make_unique<VCExpr>(VCExpr::BoolLit);
      setBoolSort(*N);
      N->Loc = E->Loc;
      N->BoolVal = true;
      return N;
    }
    }
    return fail("unsupported VCR expression kind " +
                std::to_string(static_cast<unsigned>(E->K)));
  }

  static std::string fieldVarName(const VFieldAccessExpr *F) {
    std::string Base;
    if (F->Base->K == VExpr::Var)
      Base = static_cast<const VVarExpr *>(F->Base.get())->Name;
    else if (F->Base->K == VExpr::Result)
      Base = "result";
    else
      Base = "__cppverify_unsupported_field_base";
    return Base + "." + F->Field;
  }

  llvm::Expected<std::unique_ptr<LogicExpr>>
  buildExpression(const VExpr *Expr) {
    auto Result = fromVExpr(Expr);
    std::string ValidationError;
    if (ConstructionError.empty() &&
        !validateLogicExpr(Result.get(), ValidationError))
      ConstructionError = std::move(ValidationError);
    if (!ConstructionError.empty())
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ConstructionError.c_str());
    return std::move(Result);
  }

  llvm::Expected<ObligationModule> buildPassive(const PassiveProgram &P,
                                                uint64_t MaxNodes) {
    ObligationModule M;
    M.FunctionName = P.FunctionName;
    M.FunctionIdentity = P.FunctionIdentity;
    M.ResultVarName = P.ResultVarName;
    M.HeapPrefix =
        P.OldHeapName.empty() ? std::string(VHeapName) + "_0" : P.OldHeapName;
    CurHeap = M.HeapPrefix;
    for (const auto &[InternalName, Variable] : P.ModelVariables) {
      LogicSort Sort =
          logicSortFor(Variable.Type.Kind, intModeOfVType(Variable.Type),
                       Variable.Type.BitWidth, Variable.Type.IsSigned);
      if (Sort.Kind == LogicSortKind::Invalid) {
        fail("invalid diagnostic variable sort in obligation lowering");
        continue;
      }
      DiagnosticVariable &Diagnostic = M.DiagnosticVariables[InternalName];
      Diagnostic = {Variable.DisplayName, Sort, Variable.Loc, Variable.EndLoc};
      Diagnostic.Reference = Variable.Reference;
    }
    auto traceKind = [](PassiveTraceKind Kind) {
      switch (Kind) {
      case PassiveTraceKind::Branch:
        return DiagnosticTraceKind::Branch;
      case PassiveTraceKind::Call:
        return DiagnosticTraceKind::Call;
      case PassiveTraceKind::Loop:
        return DiagnosticTraceKind::Loop;
      case PassiveTraceKind::HeapWrite:
        return DiagnosticTraceKind::HeapWrite;
      case PassiveTraceKind::Allocation:
        return DiagnosticTraceKind::Allocation;
      case PassiveTraceKind::LifetimeEnd:
        return DiagnosticTraceKind::LifetimeEnd;
      case PassiveTraceKind::Deallocation:
        return DiagnosticTraceKind::Deallocation;
      case PassiveTraceKind::Return:
        return DiagnosticTraceKind::Return;
      }
      return DiagnosticTraceKind::Branch;
    };
    auto lowerDiagnosticExpr = [&](const VExpr *Expr) {
      const unsigned SemanticQuantifierCounter = QuantifierCounter;
      QuantifierCounter = 0;
      auto Result = fromVExpr(Expr);
      QuantifierCounter = SemanticQuantifierCounter;
      return Result;
    };
    for (const PassiveTraceEvent &Event : P.TraceEvents) {
      DiagnosticTraceEvent Lowered;
      Lowered.Kind = traceKind(Event.Kind);
      Lowered.Message = Event.Message;
      Lowered.Loc = Event.Loc;
      Lowered.EndLoc = Event.EndLoc;
      Lowered.Guard = lowerDiagnosticExpr(Event.Guard.get());
      for (const PassiveTraceValue &Value : Event.Values)
        Lowered.Values.push_back(
            {Value.Label, lowerDiagnosticExpr(Value.Value.get())});
      M.TraceEvents.push_back(std::move(Lowered));
    }
    auto Everywhere = std::make_unique<VCExpr>(VCExpr::BoolLit);
    setBoolSort(*Everywhere);
    Everywhere->BoolVal = true;
    const LogicExprRef OnEveryPath(std::move(Everywhere));
    for (const auto &[InternalName, Variable] : P.ModelVariables)
      if (auto It = M.DiagnosticVariables.find(InternalName);
          It != M.DiagnosticVariables.end())
        It->second.Guard =
            Variable.Guard
                ? LogicExprRef(lowerDiagnosticExpr(Variable.Guard.get()))
                : OnEveryPath;

    std::vector<std::unique_ptr<VCExpr>> EntryAssumes;
    for (const auto &Entry : P.EntryAssumes)
      EntryAssumes.push_back(fromVExpr(Entry.get()));

    struct LoweredStmt {
      PassiveStmt::Kind Kind;
      ObligationKind ProofKind;
      uint64_t TraceEventCount;
      std::unique_ptr<VCExpr> Cond;
      std::string Note;
      bool Theorem;
      std::string Origin;
      SourceSpan Focus;
      SourceSpan Clause;
    };
    std::vector<LoweredStmt> Stmts;
    for (const auto &Stmt : P.Stmts) {
      if (!Stmt) {
        fail("null passive statement in obligation lowering");
        continue;
      }
      // A definition is the fact that the name has its value.
      if (!Stmt->Defines.empty()) {
        auto Name = std::make_unique<VCExpr>(VCExpr::Var);
        Name->Name = Stmt->Defines;
        setBoolSort(*Name);
        auto Equation = std::make_unique<VCExpr>(VCExpr::Eq);
        setBoolSort(*Equation);
        Equation->Children.push_back(std::move(Name));
        Equation->Children.push_back(fromVExpr(Stmt->Cond.get()));
        Stmts.push_back({PassiveStmt::Assume, ObligationKind::Assertion,
                         Stmt->TraceEventCount, std::move(Equation), "",
                         false, "path", {}, {}});
        continue;
      }
      Stmts.push_back({Stmt->K, obligationKind(Stmt->ProofKind),
                       Stmt->TraceEventCount, fromVExpr(Stmt->Cond.get()),
                       Stmt->Note, Stmt->Theorem, Stmt->Origin,
                       Stmt->Focus, Stmt->Clause});
    }

    std::vector<std::tuple<ObligationKind, std::unique_ptr<VCExpr>,
                           std::string, SourceSpan>>
        ExitAsserts;
    for (const PassiveExitAssert &Exit : P.ExitAsserts)
      ExitAsserts.emplace_back(obligationKind(Exit.ProofKind),
                               fromVExpr(Exit.Cond.get()), Exit.Note,
                               Exit.Anchor);

    // A theorem only where it speaks of the entry state alone: the body's
    // later states are not part of it.
    if (!P.ContractConclusions.empty()) {
      auto Contract = std::make_shared<ContractTheorem>();
      for (const auto &Entry : EntryAssumes)
        Contract->Premises.push_back(cloneLogicExpr(Entry.get()));
      for (const auto &Conclusion : P.ContractConclusions)
        Contract->Conclusions.push_back(fromVExpr(Conclusion.get()));
      std::set<std::string> Bound;
      std::vector<std::pair<std::string, LogicSort>> Free;
      for (const auto *Part : {&Contract->Premises, &Contract->Conclusions})
        for (const auto &Term : *Part)
          logicFreeVariables(Term.get(), Bound, Free);
      if (llvm::all_of(Free, [&](const auto &Variable) {
            return P.EntryVariables.count(Variable.first) != 0;
          }))
        M.Contract = std::move(Contract);
    }

    if (!ConstructionError.empty())
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ConstructionError.c_str());

    // Each goal is its condition under every assumption before it, sharing
    // their terms: it adds a negation, a disjunction, and a copy of the root
    // for each assumption. A function with many checks and assumptions still
    // has quadratically many such nodes, so the goals are built in a budget
    // and stop once they pass the limit.
    std::vector<const LogicExpr *> Built;
    for (const auto &Entry : EntryAssumes)
      Built.push_back(Entry.get());
    for (const LoweredStmt &Stmt : Stmts)
      Built.push_back(Stmt.Cond.get());
    for (const auto &Exit : ExitAsserts)
      Built.push_back(std::get<1>(Exit).get());
    const uint64_t Lowered = MaxNodes ? logicDistinctNodes(Built) : 0;
    std::optional<NodeBudget> Goals;
    Goals.emplace();
    auto size = [&] { return Lowered + Goals->built(); };
    auto oversize = [&] { return MaxNodes != 0 && size() > MaxNodes; };

    // Each assumption with where it comes from, which names its hypothesis.
    std::vector<std::pair<const VCExpr *, std::string>> Assumptions;
    for (size_t I = 0; I != EntryAssumes.size(); ++I)
      Assumptions.emplace_back(EntryAssumes[I].get(), I < P.EntryOrigins.size()
                                                          ? P.EntryOrigins[I]
                                                          : "entry");
    for (size_t I = 0; I < P.PreconditionCount && I < EntryAssumes.size(); ++I)
      M.Preconditions.push_back(cloneLogicExpr(EntryAssumes[I].get()));

    auto makeGoal = [&](const VCExpr *Condition) -> std::unique_ptr<VCExpr> {
      std::unique_ptr<VCExpr> ConditionWP = cloneLogicExpr(Condition);
      for (auto It = Assumptions.rbegin(); It != Assumptions.rend(); ++It) {
        ConditionWP =
            vcOr(vcNot(cloneLogicExpr(It->first)), std::move(ConditionWP));
        if (ConditionWP->K == VCExpr::Or)
          ConditionWP->Premise = It->second.empty() ? "fact" : It->second;
      }
      ConditionWP->Loc = Condition->Loc;
      ConditionWP->BeginLoc = Condition->BeginLoc;
      ConditionWP->EndLoc = Condition->EndLoc;
      return ConditionWP;
    };

    const std::string Identity =
        !P.FunctionIdentity.empty()
            ? P.FunctionIdentity
            : (!P.FunctionName.empty() ? P.FunctionName : "__anonymous");
    unsigned ObligationIndex = 0;
    auto appendObligation = [&](ObligationKind Kind, const VCExpr *Condition,
                                uint64_t TraceEventCount,
                                const std::string &Note = "",
                                SourceSpan Focus = {}, SourceSpan Clause = {},
                                SourceSpan Anchor = {}) {
      Obligation Item;
      Item.Kind = Kind;
      Item.Note = Note;
      Item.Focus = Focus;
      Item.Clause = Clause;
      if (Anchor.isValid())
        Item.Focus = {Condition->Loc, Condition->BeginLoc, Condition->EndLoc};
      else
        Anchor = {Condition->Loc, Condition->BeginLoc, Condition->EndLoc};
      Item.Loc = Anchor.Loc;
      Item.BeginLoc = Anchor.BeginLoc;
      Item.EndLoc = Anchor.EndLoc;
      Item.TraceEventCount = TraceEventCount;
      Item.Id = Identity + "::obligation:" + std::to_string(++ObligationIndex);
      Item.Goal = makeGoal(Condition);
      Item.CounterexampleQuery = vcNot(cloneLogicExpr(Item.Goal.get()));
      Item.CounterexampleQuery->Loc = Anchor.Loc;
      Item.CounterexampleQuery->BeginLoc = Anchor.BeginLoc;
      Item.CounterexampleQuery->EndLoc = Anchor.EndLoc;
      M.Obligations.push_back(std::move(Item));
    };

    for (const LoweredStmt &Stmt : Stmts) {
      if (Stmt.Kind == PassiveStmt::Assume) {
        Assumptions.emplace_back(Stmt.Cond.get(), Stmt.Origin);
        if (Stmt.Theorem)
          M.Theorems.push_back(cloneLogicExpr(Stmt.Cond.get()));
        continue;
      }
      appendObligation(Stmt.ProofKind, Stmt.Cond.get(), Stmt.TraceEventCount,
                       Stmt.Note, Stmt.Focus, Stmt.Clause);
      if (oversize())
        return ObligationSizeError::obligations(size(), MaxNodes);
    }
    for (const auto &[Kind, Exit, Note, Anchor] : ExitAsserts) {
      appendObligation(Kind, Exit.get(), M.TraceEvents.size(), Note, {}, {},
                       Anchor);
      if (oversize())
        return ObligationSizeError::obligations(size(), MaxNodes);
    }

    M.CorrectnessGoal = buildCompleteGoal(M.Obligations);
    M.CounterexampleQuery = vcNot(cloneLogicExpr(M.CorrectnessGoal.get()));
    if (oversize())
      return ObligationSizeError::obligations(size(), MaxNodes);
    Goals.reset();

    SpecAxiomContext AxiomContext{P.SpecFunctions, P.SpecFuel, P.HiddenSpecs,
                                  P.RevealedSpecs};
    if (llvm::Error Error = materializeLogicFunctions(
            M, AxiomContext, MaxNodes,
            MaxNodes ? obligationModuleNodeCount(M) : 0))
      return std::move(Error);

    auto RequiredFeatures = validateObligationModule(M);
    if (!RequiredFeatures)
      return RequiredFeatures.takeError();
    M.RequiredFeatures = *RequiredFeatures;
    return std::move(M);
  }
};

llvm::Expected<LogicFeatureSet>
verify::validateObligationModule(const ObligationModule &M) {
  if (M.FunctionIdentity.empty() || containsEmbeddedNul(M.FunctionIdentity))
    return llvm::createStringError(
        llvm::inconvertibleErrorCode(),
        "obligation module has an invalid function identity");
  if (containsEmbeddedNul(M.FunctionName) ||
      containsEmbeddedNul(M.ResultVarName) || containsEmbeddedNul(M.HeapPrefix))
    return llvm::createStringError(
        llvm::inconvertibleErrorCode(),
        "embedded NUL in obligation module metadata");

  std::string ValidationError;
  std::set<std::string> StableObligationIds;
  std::map<std::string, LogicSort> ModuleVariables;
  // The goals share the terms of their assumptions, so each check visits a
  // shared term once.
  llvm::DenseSet<const LogicExpr *> WellFormed, CallsChecked, FeaturesSeen;
  std::vector<const LogicExpr *> Roots;
  for (const DiagnosticTraceEvent &Event : M.TraceEvents) {
    Roots.push_back(Event.Guard.get());
    for (const DiagnosticTraceValue &Value : Event.Values)
      Roots.push_back(Value.Value.get());
  }
  for (const auto &[InternalName, Variable] : M.DiagnosticVariables)
    if (Variable.Guard)
      Roots.push_back(Variable.Guard.get());
  Roots.push_back(M.CorrectnessGoal.get());
  Roots.push_back(M.CounterexampleQuery.get());
  for (const Obligation &Item : M.Obligations) {
    Roots.push_back(Item.Goal.get());
    Roots.push_back(Item.CounterexampleQuery.get());
  }
  for (const auto &Entry : M.LogicFunctions) {
    const LogicFunctionDecl &Declaration = Entry.second;
    Roots.push_back(Declaration.StepDefinition.get());
    for (const auto &Definition : Declaration.DefinitionLevels)
      Roots.push_back(Definition.get());
    for (const auto &Measure : Declaration.Decreases)
      Roots.push_back(Measure.get());
  }
  BinderSummaries Binders(Roots);
  ScopeValidator ModuleScopes(Binders, ModuleVariables);
  auto definitionScopes = [&](const LogicExpr *Expr) {
    std::map<std::string, LogicSort> FreeVariables;
    return ScopeValidator(Binders, FreeVariables)
        .validate(Expr, ValidationError);
  };
  for (const auto &[InternalName, Variable] : M.DiagnosticVariables) {
    if (InternalName.empty() || Variable.DisplayName.empty() ||
        containsEmbeddedNul(InternalName) ||
        containsEmbeddedNul(Variable.DisplayName) ||
        containsEmbeddedNul(Variable.Source.File) ||
        !validateLogicSort(Variable.Sort, ValidationError))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has invalid diagnostic variable metadata");
    if (!validateSource(Variable.Source, ValidationError))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    auto [It, Inserted] = ModuleVariables.emplace(InternalName, Variable.Sort);
    if (!Inserted && !equivalentVariableSort(It->second, Variable.Sort))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has inconsistent diagnostic variable sort");
  }
  for (const DiagnosticTraceEvent &Event : M.TraceEvents) {
    if (containsEmbeddedNul(Event.Message) ||
        containsEmbeddedNul(Event.Source.File))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has invalid diagnostic trace metadata");
    if (!validateSource(Event.Source, ValidationError))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (!validateLogicExpr(Event.Guard.get(), ValidationError, &WellFormed) ||
        !validateLogicCalls(Event.Guard.get(), M.LogicFunctions,
                            ValidationError, &CallsChecked) ||
        !ModuleScopes.validate(Event.Guard.get(), ValidationError) ||
        Event.Guard->Sort.Kind != LogicSortKind::Bool)
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has invalid diagnostic trace metadata");
    for (const DiagnosticTraceValue &Value : Event.Values)
      if (Value.Label.empty() || containsEmbeddedNul(Value.Label) ||
          !validateLogicExpr(Value.Value.get(), ValidationError, &WellFormed) ||
          !validateLogicCalls(Value.Value.get(), M.LogicFunctions,
                              ValidationError, &CallsChecked) ||
          !ModuleScopes.validate(Value.Value.get(), ValidationError))
        return llvm::createStringError(
            llvm::inconvertibleErrorCode(),
            "obligation module has invalid diagnostic trace value");
  }
  for (const auto &[InternalName, Variable] : M.DiagnosticVariables)
    if (Variable.Guard &&
        (!validateLogicExpr(Variable.Guard.get(), ValidationError,
                            &WellFormed) ||
         !validateLogicCalls(Variable.Guard.get(), M.LogicFunctions,
                             ValidationError, &CallsChecked) ||
         !ModuleScopes.validate(Variable.Guard.get(), ValidationError) ||
         Variable.Guard->Sort.Kind != LogicSortKind::Bool))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has an invalid diagnostic variable guard");
  if (!validateLogicExpr(M.CorrectnessGoal.get(), ValidationError, &WellFormed))
    return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                   ValidationError.c_str());
  if (!validateLogicCalls(M.CorrectnessGoal.get(), M.LogicFunctions,
                          ValidationError, &CallsChecked))
    return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                   ValidationError.c_str());
  if (!ModuleScopes.validate(M.CorrectnessGoal.get(), ValidationError))
    return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                   ValidationError.c_str());
  if (M.CorrectnessGoal->Sort.Kind != LogicSortKind::Bool)
    return llvm::createStringError(llvm::inconvertibleErrorCode(),
                                   "complete correctness goal is not bool");
  if (!validateLogicExpr(M.CounterexampleQuery.get(), ValidationError,
                         &WellFormed))
    return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                   ValidationError.c_str());
  if (!validateLogicCalls(M.CounterexampleQuery.get(), M.LogicFunctions,
                          ValidationError, &CallsChecked))
    return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                   ValidationError.c_str());
  if (!ModuleScopes.validate(M.CounterexampleQuery.get(), ValidationError))
    return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                   ValidationError.c_str());
  if (M.CounterexampleQuery->Sort.Kind != LogicSortKind::Bool)
    return llvm::createStringError(llvm::inconvertibleErrorCode(),
                                   "complete counterexample query is not bool");
  if (!isExactNegation(M.CounterexampleQuery.get(), M.CorrectnessGoal.get()))
    return llvm::createStringError(
        llvm::inconvertibleErrorCode(),
        "complete counterexample query is not the exact negation of its goal");

  LogicFeatureSet RequiredFeatures = 0;
  collectRequiredFeatures(M.CorrectnessGoal.get(), RequiredFeatures,
                          &FeaturesSeen);
  collectRequiredFeatures(M.CounterexampleQuery.get(), RequiredFeatures,
                          &FeaturesSeen);

  std::set<std::string> ObligationIds;
  for (const Obligation &Item : M.Obligations) {
    if (Item.Id.empty() || containsEmbeddedNul(Item.Id) ||
        containsEmbeddedNul(Item.StableId) ||
        containsEmbeddedNul(Item.Source.File) ||
        !ObligationIds.insert(Item.Id).second)
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has an empty or duplicate obligation identity");
    if ((!Item.StableId.empty() &&
         !StableObligationIds.insert(Item.StableId).second) ||
        containsEmbeddedNul(Item.Source.File))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has an invalid stable diagnostic identity");
    for (const ObligationSource *Source :
         {&Item.Source, &Item.FocusSource, &Item.ClauseSource}) {
      if (containsEmbeddedNul(Source->File))
        return llvm::createStringError(
            llvm::inconvertibleErrorCode(),
            "obligation module has an invalid diagnostic source");
      if (!validateSource(*Source, ValidationError))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
    }
    if (Item.TraceEventCount > M.TraceEvents.size())
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "obligation module has an invalid diagnostic trace prefix");
    if (!validateLogicExpr(Item.Goal.get(), ValidationError, &WellFormed))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (!validateLogicCalls(Item.Goal.get(), M.LogicFunctions, ValidationError,
                            &CallsChecked))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (!ModuleScopes.validate(Item.Goal.get(), ValidationError))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (Item.Goal->Sort.Kind != LogicSortKind::Bool)
      return llvm::createStringError(llvm::inconvertibleErrorCode(),
                                     "individual correctness goal is not bool");
    if (!validateLogicExpr(Item.CounterexampleQuery.get(), ValidationError,
                           &WellFormed))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (!validateLogicCalls(Item.CounterexampleQuery.get(), M.LogicFunctions,
                            ValidationError, &CallsChecked))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (!ModuleScopes.validate(Item.CounterexampleQuery.get(), ValidationError))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                     ValidationError.c_str());
    if (Item.CounterexampleQuery->Sort.Kind != LogicSortKind::Bool)
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "individual counterexample query is not bool");
    if (!isExactNegation(Item.CounterexampleQuery.get(), Item.Goal.get()))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "individual counterexample query is not the exact negation of its "
          "goal");
    collectRequiredFeatures(Item.Goal.get(), RequiredFeatures, &FeaturesSeen);
    collectRequiredFeatures(Item.CounterexampleQuery.get(), RequiredFeatures,
                            &FeaturesSeen);
  }

  std::unique_ptr<LogicExpr> CanonicalGoal = buildCompleteGoal(M.Obligations);
  if (!equalLogicExpr(M.CorrectnessGoal.get(), CanonicalGoal.get()))
    return llvm::createStringError(
        llvm::inconvertibleErrorCode(),
        "complete correctness goal does not match the ordered obligations");

  for (const auto &[Identity, Declaration] : M.LogicFunctions) {
    if (Identity.empty() || containsEmbeddedNul(Identity) ||
        Declaration.Identity != Identity ||
        containsEmbeddedNul(Declaration.DisplayName))
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "logical function declaration identity mismatch");
    if (!validateLogicSort(Declaration.ResultSort, ValidationError) ||
        Declaration.ResultSort.Kind == LogicSortKind::Heap)
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "logical function has an invalid result sort");
    if (Declaration.DefinitionLevels.size() != Declaration.DefinitionFuel)
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "logical function definition count does not match its fuel");
    // Fuel 0 without a definition is an archive from before definitions were
    // kept for hidden functions; its counterexamples cannot be checked.
    if (Declaration.DefinitionFuel != 0 && !Declaration.StepDefinition)
      return llvm::createStringError(
          llvm::inconvertibleErrorCode(),
          "logical function step definition does not match its fuel");
    std::map<std::string, LogicSort> Parameters;
    for (const LogicFunctionParameter &Parameter : Declaration.Parameters) {
      if (Parameter.Name.empty() || containsEmbeddedNul(Parameter.Name) ||
          !validateLogicSort(Parameter.Sort, ValidationError) ||
          !Parameters.emplace(Parameter.Name, Parameter.Sort).second)
        return llvm::createStringError(
            llvm::inconvertibleErrorCode(),
            "logical function has an invalid or duplicate parameter");
      if (Parameter.Sort.Kind == LogicSortKind::Heap)
        RequiredFeatures |= logicFeature(LogicFeature::HeapFunctions) |
                            logicFeature(LogicFeature::HeapArrays) |
                            logicFeature(LogicFeature::MathematicalIntegers);
      if (Parameter.Sort.isCollection())
        RequiredFeatures |=
            logicFeature(collectionFeature(Parameter.Sort.Kind)) |
            logicFeature(LogicFeature::MathematicalIntegers);
    }
    if (Declaration.StepDefinition) {
      if (!validateLogicExpr(Declaration.StepDefinition.get(), ValidationError,
                             &WellFormed))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
      if (Declaration.StepDefinition->Sort.Kind !=
              Declaration.ResultSort.Kind ||
          Declaration.StepDefinition->Sort.BitWidth !=
              Declaration.ResultSort.BitWidth ||
          Declaration.StepDefinition->Sort.Signedness !=
              Declaration.ResultSort.Signedness)
        return llvm::createStringError(
            llvm::inconvertibleErrorCode(),
            "logical function step result sort mismatch");
      if (!validateLogicCalls(Declaration.StepDefinition.get(),
                              M.LogicFunctions, ValidationError,
                              &CallsChecked) ||
          !definitionScopes(Declaration.StepDefinition.get()) ||
          !validateDefinitionVariables(Declaration.StepDefinition.get(),
                                       Parameters, {}, ValidationError))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
      collectRequiredFeatures(Declaration.StepDefinition.get(),
                              RequiredFeatures, &FeaturesSeen);
    }
    for (const auto &Definition : Declaration.DefinitionLevels) {
      if (!validateLogicExpr(Definition.get(), ValidationError, &WellFormed))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
      if (Definition->Sort.Kind != Declaration.ResultSort.Kind ||
          Definition->Sort.BitWidth != Declaration.ResultSort.BitWidth ||
          Definition->Sort.Signedness != Declaration.ResultSort.Signedness)
        return llvm::createStringError(
            llvm::inconvertibleErrorCode(),
            "logical function definition result sort mismatch");
      if (!validateLogicCalls(Definition.get(), M.LogicFunctions,
                              ValidationError, &CallsChecked) ||
          !definitionScopes(Definition.get()) ||
          !validateDefinitionVariables(Definition.get(), Parameters, {},
                                       ValidationError))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
      collectRequiredFeatures(Definition.get(), RequiredFeatures,
                              &FeaturesSeen);
    }
    // A measure only chooses an induction or Lean's termination argument,
    // so it adds no feature; it must still be an integer over the
    // parameters.
    for (const auto &Measure : Declaration.Decreases) {
      if (!validateLogicExpr(Measure.get(), ValidationError, &WellFormed))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
      if (Measure->Sort.Kind != LogicSortKind::MathematicalInteger &&
          Measure->Sort.Kind != LogicSortKind::BitVector)
        return llvm::createStringError(
            llvm::inconvertibleErrorCode(),
            "logical function termination measure is not an integer");
      if (!validateLogicCalls(Measure.get(), M.LogicFunctions, ValidationError,
                              &CallsChecked) ||
          !definitionScopes(Measure.get()) ||
          !validateDefinitionVariables(Measure.get(), Parameters, {},
                                       ValidationError))
        return llvm::createStringError(llvm::inconvertibleErrorCode(), "%s",
                                       ValidationError.c_str());
    }
  }
  return RequiredFeatures;
}

char ObligationSizeError::ID = 0;

llvm::Error ObligationSizeError::obligations(uint64_t Nodes, uint64_t Limit) {
  return llvm::make_error<ObligationSizeError>(
      "the proof obligations", Nodes, Limit,
      "each check repeats every assumption before it, so split the function "
      "or raise the limit");
}

void ObligationSizeError::log(llvm::raw_ostream &OS) const {
  OS << What << " would take at least " << Nodes
     << " expression nodes, more than the limit of " << Limit
     << " (--max-query-nodes): " << Advice;
}

llvm::Expected<ObligationModule>
verify::buildObligationModule(const PassiveProgram &P, uint64_t MaxNodes) {
  ObligationBuilder B(P.ResultVarName,
                      P.OldHeapName.empty() ? std::string(VHeapName) + "_0"
                                            : P.OldHeapName,
                      P.CallerIntMode, P.HeapVariables,
                      /*ForceCallerMode=*/false, &P.SpecFunctions);
  if (const auto &Over = P.TooLarge)
    return llvm::make_error<ObligationSizeError>(Over->What, Over->Nodes,
                                                 Over->Limit, Over->Advice);
  auto Module = B.buildPassive(P, MaxNodes);
  if (Module) {
    Module->AssumedPosts = P.AssumedPosts;
    Module->AssumedUnfoldings = P.AssumedUnfoldings;
    Module->InductivePosts = P.InductivePosts;
  }
  return Module;
}

llvm::Expected<std::unique_ptr<LogicExpr>>
verify::lowerLogicExpr(const VExpr *E, const std::string &ResultVar,
                       const std::string &CurHeap, VIntMode CallerMode,
                       const FunctionMap *Functions) {
  ObligationBuilder B(ResultVar, CurHeap, CallerMode, {},
                      /*ForceCallerMode=*/false, Functions);
  return B.buildExpression(E);
}