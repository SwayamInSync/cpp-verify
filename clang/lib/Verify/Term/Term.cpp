//===--- Term.cpp - Shared, normalised logic terms ------------------------===//

#include "Term.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include <cassert>

using namespace clang;
using namespace clang::verify;

static bool sameSort(const LogicSort &A, const LogicSort &B) {
  return A.Kind == B.Kind && A.BitWidth == B.BitWidth &&
         A.Signedness == B.Signedness;
}

static void profileSort(llvm::FoldingSetNodeID &ID, const LogicSort &Sort) {
  ID.AddInteger(static_cast<unsigned>(Sort.Kind));
  ID.AddInteger(Sort.BitWidth);
  ID.AddInteger(static_cast<unsigned>(Sort.Signedness));
}

// Strings are interned, so their address and length identify them.
static void profileText(llvm::FoldingSetNodeID &ID, llvm::StringRef Text) {
  ID.AddPointer(Text.data());
  ID.AddInteger(Text.size());
}

void Term::Profile(llvm::FoldingSetNodeID &ID) const {
  ID.AddInteger(static_cast<unsigned>(K));
  profileSort(ID, Sort);
  ID.AddInteger(Children.size());
  for (TermRef Child : Children)
    ID.AddPointer(Child);
  profileText(ID, Text);
  ID.AddInteger(static_cast<unsigned>(OverflowOp));
  ID.AddInteger(static_cast<unsigned>(CollectionOp));
  ID.AddInteger(Binders.size());
  for (const TermBinder &Binder : Binders) {
    profileText(ID, Binder.Name);
    profileSort(ID, Binder.Sort);
  }
  ID.AddInteger(Triggers.size());
  for (llvm::ArrayRef<TermRef> Set : Triggers) {
    ID.AddInteger(Set.size());
    for (TermRef Pattern : Set)
      ID.AddPointer(Pattern);
  }
  ID.AddInteger(static_cast<unsigned>(Weight));
}

TermContext::TermContext(bool Normalise)
    : Normalise(Normalise), Strings(Allocator) {
  True = raw(LogicExpr::True, LogicSort::boolSort(), {});
  False = raw(LogicExpr::False, LogicSort::boolSort(), {});
}

TermRef TermContext::unique(Term &Proto) {
  llvm::FoldingSetNodeID ID;
  Proto.Profile(ID);
  void *Position = nullptr;
  if (Term *Existing = Terms.FindNodeOrInsertPos(ID, Position))
    return Existing;
  Term *Node = new (Allocator.Allocate<Term>()) Term(Proto);
  Node->Id = NextId++;
  Node->Children = Proto.Children.copy(Allocator);
  Node->Binders = Proto.Binders.copy(Allocator);
  if (!Proto.Triggers.empty()) {
    auto *Sets = Allocator.Allocate<llvm::ArrayRef<TermRef>>(
        Proto.Triggers.size());
    for (size_t I = 0; I != Proto.Triggers.size(); ++I) {
      llvm::ArrayRef<TermRef> Set = Proto.Triggers[I];
      new (&Sets[I]) llvm::ArrayRef<TermRef>(Set.copy(Allocator));
    }
    Node->Triggers = llvm::ArrayRef(Sets, Proto.Triggers.size());
  }
  Terms.InsertNode(Node, Position);
  return Node;
}

TermRef TermContext::raw(LogicExpr::Kind K, const LogicSort &Sort,
                         llvm::ArrayRef<TermRef> Children) {
  Term Proto;
  Proto.K = K;
  Proto.Sort = Sort;
  Proto.Children = Children;
  return unique(Proto);
}

/// An optional '-' and at least one digit.
[[maybe_unused]] static bool isDecimal(llvm::StringRef Text) {
  Text.consume_front("-");
  return !Text.empty() &&
         Text.find_first_not_of("0123456789") == llvm::StringRef::npos;
}

static llvm::APInt parseDecimal(llvm::StringRef Text) {
  unsigned Bits = llvm::APInt::getSufficientBitsNeeded(Text, 10) + 1;
  return llvm::APInt(Bits, Text, 10);
}

static std::string printDecimal(const llvm::APInt &Value) {
  llvm::SmallString<64> Text;
  Value.toString(Text, 10, /*Signed=*/true);
  return std::string(Text);
}

TermRef TermContext::literal(llvm::StringRef Decimal, const LogicSort &Sort) {
  assert(isDecimal(Decimal) && "literal is not a decimal number");
  // One spelling per value: no leading zeros and no negative zero.
  std::string Canonical = printDecimal(parseDecimal(Decimal));
  Term Proto;
  Proto.K = LogicExpr::IntLit;
  Proto.Sort = Sort;
  Proto.Text = intern(Canonical);
  return unique(Proto);
}

TermRef TermContext::literal(int64_t Value, const LogicSort &Sort) {
  return literal(std::to_string(Value), Sort);
}

TermRef TermContext::variable(llvm::StringRef Name, const LogicSort &Sort) {
  Term Proto;
  Proto.K = LogicExpr::Var;
  Proto.Sort = Sort;
  Proto.Text = intern(Name);
  return unique(Proto);
}

TermRef TermContext::notTerm(TermRef Operand) {
  if (Normalise) {
    if (Operand->isTrue())
      return False;
    if (Operand->isFalse())
      return True;
    if (Operand->kind() == LogicExpr::Not)
      return Operand->child(0);
  }
  return raw(LogicExpr::Not, LogicSort::boolSort(), {Operand});
}

TermRef TermContext::connective(LogicExpr::Kind K,
                                llvm::ArrayRef<TermRef> Operands) {
  const bool IsAnd = K == LogicExpr::And;
  TermRef Neutral = IsAnd ? True : False;
  TermRef Absorbing = IsAnd ? False : True;
  if (!Normalise) {
    if (Operands.empty())
      return Neutral;
    if (Operands.size() == 1)
      return Operands.front();
    return raw(K, LogicSort::boolSort(), Operands);
  }
  // Operands in their first order of appearance, each once. An operand
  // beside its negation decides the connective.
  llvm::SmallVector<TermRef, 8> Kept;
  llvm::SmallPtrSet<TermRef, 8> Seen, Negated;
  auto Add = [&](TermRef Operand) {
    if (Operand == Neutral || !Seen.insert(Operand).second)
      return true;
    if (Operand == Absorbing || Negated.count(Operand))
      return false;
    if (Operand->kind() == LogicExpr::Not) {
      if (Seen.count(Operand->child(0)))
        return false;
      Negated.insert(Operand->child(0));
    }
    Kept.push_back(Operand);
    return true;
  };
  for (TermRef Operand : Operands) {
    if (Operand->kind() == K) {
      for (TermRef Inner : Operand->children())
        if (!Add(Inner))
          return Absorbing;
    } else if (!Add(Operand)) {
      return Absorbing;
    }
  }
  if (Kept.empty())
    return Neutral;
  if (Kept.size() == 1)
    return Kept.front();
  return raw(K, LogicSort::boolSort(), Kept);
}

TermRef TermContext::andTerm(llvm::ArrayRef<TermRef> Operands) {
  return connective(LogicExpr::And, Operands);
}

TermRef TermContext::orTerm(llvm::ArrayRef<TermRef> Operands) {
  return connective(LogicExpr::Or, Operands);
}

TermRef TermContext::implies(TermRef Premise, TermRef Conclusion) {
  return orTerm({notTerm(Premise), Conclusion});
}

TermRef TermContext::ite(TermRef Condition, TermRef Then, TermRef Else) {
  return make(LogicExpr::Ite, Then->sort(), {Condition, Then, Else});
}

TermRef TermContext::equal(TermRef Left, TermRef Right) {
  return comparison(LogicExpr::Eq, Left, Right);
}

static bool isMathLiteral(TermRef T) {
  return T->isLiteral() && T->sort().Kind == LogicSortKind::MathematicalInteger;
}

TermRef TermContext::comparison(LogicExpr::Kind K, TermRef Left,
                                TermRef Right) {
  if (Normalise) {
    // A term has one value, so it equals itself in every sort.
    if (Left == Right)
      return boolean(K == LogicExpr::Eq || K == LogicExpr::Le ||
                     K == LogicExpr::Ge);
    // Machine literals are left to the adapters, which own their ranges.
    if (isMathLiteral(Left) && isMathLiteral(Right)) {
      llvm::APInt L = parseDecimal(Left->text());
      llvm::APInt R = parseDecimal(Right->text());
      unsigned Bits = std::max(L.getBitWidth(), R.getBitWidth());
      L = L.sext(Bits);
      R = R.sext(Bits);
      switch (K) {
      case LogicExpr::Eq:
        return boolean(L == R);
      case LogicExpr::Ne:
        return boolean(L != R);
      case LogicExpr::Lt:
        return boolean(L.slt(R));
      case LogicExpr::Le:
        return boolean(L.sle(R));
      case LogicExpr::Gt:
        return boolean(L.sgt(R));
      case LogicExpr::Ge:
        return boolean(L.sge(R));
      default:
        break;
      }
    }
  }
  return raw(K, LogicSort::boolSort(), {Left, Right});
}

static bool isLiteralValue(TermRef T, llvm::StringRef Value) {
  return T->isLiteral() && T->text() == Value;
}

TermRef TermContext::arithmetic(LogicExpr::Kind K, const LogicSort &Sort,
                                llvm::ArrayRef<TermRef> Children) {
  if (!Normalise)
    return raw(K, Sort, Children);
  const bool Math = Sort.Kind == LogicSortKind::MathematicalInteger;
  auto Is = [&](TermRef T) { return sameSort(T->sort(), Sort); };
  if (K == LogicExpr::Neg) {
    TermRef X = Children[0];
    if (Math && isMathLiteral(X))
      return literal(printDecimal(-parseDecimal(X->text()).sext(
                         parseDecimal(X->text()).getBitWidth() + 1)),
                     Sort);
    // Holds in the integers and modulo a power of two alike.
    if (X->kind() == LogicExpr::Neg && Is(X->child(0)))
      return X->child(0);
    return raw(K, Sort, Children);
  }
  TermRef L = Children[0], R = Children[1];
  if (Math && isMathLiteral(L) && isMathLiteral(R)) {
    llvm::APInt A = parseDecimal(L->text()), B = parseDecimal(R->text());
    // Wide enough that no operation wraps.
    unsigned Bits = K == LogicExpr::Mul
                        ? A.getBitWidth() + B.getBitWidth()
                        : std::max(A.getBitWidth(), B.getBitWidth()) + 1;
    A = A.sext(Bits);
    B = B.sext(Bits);
    return literal(printDecimal(K == LogicExpr::Add   ? A + B
                                : K == LogicExpr::Sub ? A - B
                                                      : A * B),
                   Sort);
  }
  // The identities below hold in the integers and modulo a power of two. A
  // one-bit signed sort has no literal 1.
  const bool HasOne = Sort.Kind != LogicSortKind::BitVector || Sort.BitWidth > 1;
  switch (K) {
  case LogicExpr::Add:
    if (isLiteralValue(L, "0") && Is(L) && Is(R))
      return R;
    if (isLiteralValue(R, "0") && Is(L) && Is(R))
      return L;
    break;
  case LogicExpr::Sub:
    if (isLiteralValue(R, "0") && Is(L) && Is(R))
      return L;
    if (L == R && Is(L))
      return literal("0", Sort);
    break;
  case LogicExpr::Mul:
    if ((isLiteralValue(L, "0") && Is(L) && Is(R)) ||
        (isLiteralValue(R, "0") && Is(L) && Is(R)))
      return literal("0", Sort);
    if (HasOne && isLiteralValue(L, "1") && Is(L) && Is(R))
      return R;
    if (HasOne && isLiteralValue(R, "1") && Is(L) && Is(R))
      return L;
    break;
  default:
    break;
  }
  return raw(K, Sort, Children);
}

TermRef TermContext::make(LogicExpr::Kind K, const LogicSort &Sort,
                          llvm::ArrayRef<TermRef> Children) {
  switch (K) {
  case LogicExpr::True:
    return True;
  case LogicExpr::False:
    return False;
  case LogicExpr::Not:
    return notTerm(Children[0]);
  case LogicExpr::And:
  case LogicExpr::Or:
    return connective(K, Children);
  case LogicExpr::Ite: {
    TermRef C = Children[0], Then = Children[1], Else = Children[2];
    if (Normalise) {
      if (C->isTrue() && sameSort(Then->sort(), Sort))
        return Then;
      if (C->isFalse() && sameSort(Else->sort(), Sort))
        return Else;
      if (Then == Else && sameSort(Then->sort(), Sort))
        return Then;
      if (Sort.Kind == LogicSortKind::Bool) {
        if (Then->isTrue() && Else->isFalse())
          return C;
        if (Then->isFalse() && Else->isTrue())
          return notTerm(C);
      }
    }
    return raw(K, Sort, Children);
  }
  case LogicExpr::Eq:
  case LogicExpr::Ne:
  case LogicExpr::Lt:
  case LogicExpr::Le:
  case LogicExpr::Gt:
  case LogicExpr::Ge:
    return comparison(K, Children[0], Children[1]);
  case LogicExpr::Add:
  case LogicExpr::Sub:
  case LogicExpr::Mul:
  case LogicExpr::Neg:
    return arithmetic(K, Sort, Children);
  case LogicExpr::IntLit:
  case LogicExpr::BoolLit:
  case LogicExpr::Var:
  case LogicExpr::Forall:
  case LogicExpr::Exists:
  case LogicExpr::NoOverflow:
  case LogicExpr::SpecCall:
  case LogicExpr::Collection:
    assert(false && "this kind has a constructor of its own");
    return nullptr;
  default:
    return raw(K, Sort, Children);
  }
}

TermRef TermContext::specCall(llvm::StringRef Callee, const LogicSort &Sort,
                              llvm::ArrayRef<TermRef> Arguments) {
  Term Proto;
  Proto.K = LogicExpr::SpecCall;
  Proto.Sort = Sort;
  Proto.Children = Arguments;
  Proto.Text = intern(Callee);
  return unique(Proto);
}

TermRef TermContext::collection(LogicCollectionOp Op, const LogicSort &Sort,
                                llvm::ArrayRef<TermRef> Operands) {
  Term Proto;
  Proto.K = LogicExpr::Collection;
  Proto.Sort = Sort;
  Proto.Children = Operands;
  Proto.CollectionOp = Op;
  return unique(Proto);
}

TermRef TermContext::noOverflow(LogicOverflowOp Op,
                                llvm::ArrayRef<TermRef> Operands) {
  Term Proto;
  Proto.K = LogicExpr::NoOverflow;
  Proto.Sort = LogicSort::boolSort();
  Proto.Children = Operands;
  Proto.OverflowOp = Op;
  return unique(Proto);
}

TermRef TermContext::quantifier(LogicExpr::Kind K,
                                llvm::ArrayRef<TermBinder> Binders,
                                llvm::ArrayRef<TermRef> Children,
                                llvm::ArrayRef<llvm::ArrayRef<TermRef>> Triggers,
                                QuantifierWeight Weight) {
  assert((K == LogicExpr::Forall || K == LogicExpr::Exists) &&
         !Binders.empty() &&
         (Children.size() == 1 ||
          (Children.size() == 3 && Binders.size() == 1)) &&
         "malformed quantifier");
  if (Normalise) {
    // The integers are not empty, and no range makes a false body true or a
    // true body false.
    TermRef Body = Children.back();
    if (K == LogicExpr::Forall && Body->isTrue())
      return True;
    if (K == LogicExpr::Exists && Body->isFalse())
      return False;
  }
  llvm::SmallVector<TermBinder, 2> Interned;
  for (const TermBinder &Binder : Binders)
    Interned.push_back({intern(Binder.Name), Binder.Sort});
  Term Proto;
  Proto.K = K;
  Proto.Sort = LogicSort::boolSort();
  Proto.Children = Children;
  Proto.Binders = Interned;
  Proto.Triggers = Triggers;
  Proto.Weight = Weight;
  return unique(Proto);
}

/// The sort a quantifier's variable has where its body uses it.
static bool binderSort(const LogicExpr *Expr, llvm::StringRef Name,
                       LogicSort &Sort,
                       llvm::SmallPtrSetImpl<const LogicExpr *> &Visited) {
  if (!Visited.insert(Expr).second)
    return false;
  if (Expr->K == LogicExpr::Var && Expr->Name == Name) {
    Sort = Expr->Sort;
    return true;
  }
  for (const LogicExprRef &Child : Expr->Children)
    if (binderSort(Child.get(), Name, Sort, Visited))
      return true;
  return false;
}

TermRef TermContext::import(const LogicExpr *Expr) {
  if (auto It = Imported.find(Expr); It != Imported.end())
    return It->second;
  llvm::SmallVector<TermRef, 4> Children;
  for (const LogicExprRef &Child : Expr->Children)
    Children.push_back(import(Child.get()));
  TermRef Result = nullptr;
  switch (Expr->K) {
  case LogicExpr::BoolLit:
    Result = boolean(Expr->BoolVal);
    break;
  case LogicExpr::IntLit:
    Result = literal(Expr->IntVal, Expr->Sort);
    break;
  case LogicExpr::Var:
    Result = variable(Expr->Name, Expr->Sort);
    break;
  case LogicExpr::SpecCall:
    Result = specCall(Expr->SpecCallee, Expr->Sort, Children);
    break;
  case LogicExpr::Collection:
    Result = collection(Expr->CollectionOp, Expr->Sort, Children);
    break;
  case LogicExpr::NoOverflow:
    Result = noOverflow(Expr->OverflowOp, Children);
    break;
  case LogicExpr::Forall:
  case LogicExpr::Exists: {
    LogicSort Sort = LogicSort::mathematicalInteger();
    llvm::SmallPtrSet<const LogicExpr *, 16> Visited;
    binderSort(Expr->Children.back().get(), Expr->Binder, Sort, Visited);
    llvm::SmallVector<TermRef, 2> Patterns;
    for (const LogicExprRef &Pattern : Expr->Patterns)
      Patterns.push_back(import(Pattern.get()));
    llvm::ArrayRef<TermRef> Set = Patterns;
    Result = quantifier(Expr->K, TermBinder{Expr->Binder, Sort}, Children,
                        Patterns.empty()
                            ? llvm::ArrayRef<llvm::ArrayRef<TermRef>>()
                            : llvm::ArrayRef<llvm::ArrayRef<TermRef>>(Set));
    break;
  }
  default:
    Result = make(Expr->K, Expr->Sort, Children);
    break;
  }
  Imported[Expr] = Result;
  return Result;
}

std::unique_ptr<LogicExpr> TermContext::lowerNode(TermRef T) {
  auto Node = std::make_unique<LogicExpr>(T->kind());
  Node->Sort = T->sort();
  switch (T->kind()) {
  case LogicExpr::IntLit:
    Node->IntVal = T->text().str();
    break;
  case LogicExpr::Var:
    Node->Name = T->text().str();
    break;
  case LogicExpr::SpecCall:
    Node->SpecCallee = T->text().str();
    break;
  case LogicExpr::Collection:
    Node->CollectionOp = T->collectionOp();
    break;
  case LogicExpr::NoOverflow:
    Node->OverflowOp = T->overflowOp();
    break;
  default:
    break;
  }
  // A LogicExpr connective has two operands: a longer one nests to the right.
  if ((T->kind() == LogicExpr::And || T->kind() == LogicExpr::Or) &&
      T->children().size() > 2) {
    llvm::ArrayRef<TermRef> Operands = T->children();
    LogicExprRef Tail = lowerShared(Operands.back());
    for (size_t I = Operands.size() - 1; I-- > 1;) {
      auto Pair = std::make_unique<LogicExpr>(T->kind());
      Pair->Sort = T->sort();
      Pair->Children.push_back(lowerShared(Operands[I]));
      Pair->Children.push_back(Tail);
      Tail = LogicExprRef(Pair.release());
    }
    Node->Children.push_back(lowerShared(Operands.front()));
    Node->Children.push_back(Tail);
    return Node;
  }
  if (!T->isQuantifier()) {
    for (TermRef Child : T->children())
      Node->Children.push_back(lowerShared(Child));
    return Node;
  }
  // One LogicExpr quantifier per variable, the body and the triggers under
  // the innermost.
  llvm::ArrayRef<TermBinder> Binders = T->binders();
  auto Inner = std::make_unique<LogicExpr>(T->kind());
  Inner->Sort = T->sort();
  Inner->Binder = Binders.back().Name.str();
  for (TermRef Child : T->children())
    Inner->Children.push_back(lowerShared(Child));
  if (!T->triggers().empty())
    for (TermRef Pattern : T->triggers().front())
      Inner->Patterns.push_back(lowerShared(Pattern));
  for (size_t I = Binders.size() - 1; I-- > 0;) {
    auto Outer = std::make_unique<LogicExpr>(T->kind());
    Outer->Sort = T->sort();
    Outer->Binder = Binders[I].Name.str();
    Outer->Children.push_back(LogicExprRef(Inner.release()));
    Inner = std::move(Outer);
  }
  return Inner;
}

LogicExprRef TermContext::lowerShared(TermRef T) {
  if (auto It = Lowered.find(T); It != Lowered.end())
    return It->second;
  LogicExprRef Result(lowerNode(T).release());
  Lowered[T] = Result;
  return Result;
}

std::unique_ptr<LogicExpr> TermContext::lower(TermRef T) {
  return lowerNode(T);
}
