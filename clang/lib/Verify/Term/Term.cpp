//===--- Term.cpp - Shared, normalised logic terms ------------------------===//

#include "Term.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Support/ErrorHandling.h"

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

/// A term that cannot be built is a bug in its producer: stop, in every
/// build, so that no later stage gives it a meaning.
[[noreturn]] static void malformed(const char *What) {
  llvm::report_fatal_error(llvm::Twine("malformed term: ") + What);
}

static bool isBool(TermRef T) { return T->sort().Kind == LogicSortKind::Bool; }

static bool isNumeric(const LogicSort &Sort) {
  return Sort.Kind == LogicSortKind::MathematicalInteger ||
         Sort.Kind == LogicSortKind::BitVector ||
         Sort.Kind == LogicSortKind::Pointer;
}

/// Literals longer than this are not folded: the result of an operation
/// then fits the numerals a module may hold (MaxLogicIntegerBitWidth bits
/// are under 1300 digits).
static constexpr unsigned MaxFoldedBits = MaxLogicIntegerBitWidth;

/// An optional '-' and at least one digit.
static bool isDecimal(llvm::StringRef Text) {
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
  if (!isDecimal(Decimal))
    malformed("a literal is not a decimal number");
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
  if (Normalise && isBool(Operand)) {
    if (Operand->isTrue())
      return False;
    if (Operand->isFalse())
      return True;
    if (Operand->kind() == LogicExpr::Not && isBool(Operand->child(0)))
      return Operand->child(0);
  }
  return raw(LogicExpr::Not, LogicSort::boolSort(), {Operand});
}

TermRef TermContext::connective(LogicExpr::Kind K,
                                llvm::ArrayRef<TermRef> Operands) {
  const bool IsAnd = K == LogicExpr::And;
  TermRef Neutral = IsAnd ? True : False;
  TermRef Absorbing = IsAnd ? False : True;
  // An operand that is not a truth value makes the term ill-sorted: it is
  // kept as written for the validator to reject.
  if (!Normalise || !llvm::all_of(Operands, isBool)) {
    if (Operands.empty())
      return Neutral;
    if (Operands.size() == 1 && isBool(Operands.front()))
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
    // A term has one value, so it equals itself in every sort, and is
    // neither below nor above itself in the ordered ones.
    if (Left == Right && (K == LogicExpr::Eq || K == LogicExpr::Ne ||
                          isNumeric(Left->sort())))
      return boolean(K == LogicExpr::Eq || K == LogicExpr::Le ||
                     K == LogicExpr::Ge);
    // Machine literals are left to the adapters, which own their ranges.
    if (isMathLiteral(Left) && isMathLiteral(Right)) {
      // The text of a literal is canonical, so comparing needs no bound.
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
    if (Math && isMathLiteral(X)) {
      llvm::APInt Value = parseDecimal(X->text());
      if (Value.getBitWidth() <= MaxFoldedBits)
        return literal(printDecimal(-Value.sext(Value.getBitWidth() + 1)),
                       Sort);
    }
    // Holds in the integers and modulo a power of two alike, where each
    // negation keeps the sort.
    if (X->kind() == LogicExpr::Neg && Is(X) && Is(X->child(0)))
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
    if (Bits <= MaxFoldedBits) {
      A = A.sext(Bits);
      B = B.sext(Bits);
      return literal(printDecimal(K == LogicExpr::Add   ? A + B
                                  : K == LogicExpr::Sub ? A - B
                                                        : A * B),
                     Sort);
    }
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

/// The operand count of a kind built by make; zero for the others.
static unsigned fixedArity(LogicExpr::Kind K) {
  switch (K) {
  case LogicExpr::Not:
  case LogicExpr::Neg:
  case LogicExpr::BitNot:
  case LogicExpr::ValidPtr:
  case LogicExpr::IntToBv:
  case LogicExpr::BvToInt:
  case LogicExpr::BvResize:
    return 1;
  case LogicExpr::Eq:
  case LogicExpr::Ne:
  case LogicExpr::Lt:
  case LogicExpr::Le:
  case LogicExpr::Gt:
  case LogicExpr::Ge:
  case LogicExpr::Add:
  case LogicExpr::Sub:
  case LogicExpr::Mul:
  case LogicExpr::Div:
  case LogicExpr::Rem:
  case LogicExpr::BitAnd:
  case LogicExpr::BitOr:
  case LogicExpr::BitXor:
  case LogicExpr::Shl:
  case LogicExpr::Shr:
  case LogicExpr::Select:
    return 2;
  case LogicExpr::Ite:
  case LogicExpr::Store:
    return 3;
  default:
    return 0;
  }
}

TermRef TermContext::make(LogicExpr::Kind K, const LogicSort &Sort,
                          llvm::ArrayRef<TermRef> Children) {
  for (TermRef Child : Children)
    if (!Child)
      malformed("a null operand");
  if (unsigned Arity = fixedArity(K); Arity != 0 && Children.size() != Arity)
    malformed("an unexpected operand count");
  if ((K == LogicExpr::True || K == LogicExpr::False) && !Children.empty())
    malformed("an unexpected operand count");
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
    if (Normalise && isBool(C)) {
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
    malformed("this kind has a constructor of its own");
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
  if ((K != LogicExpr::Forall && K != LogicExpr::Exists) || Binders.empty() ||
      !(Children.size() == 1 ||
        (Children.size() == 3 && Binders.size() == 1)))
    malformed("a quantifier");
  for (TermRef Child : Children)
    if (!Child)
      malformed("a null operand");
  if (Normalise) {
    // Every instance of a true body is true, and no instance of a false
    // body is. (An empty range makes the other two cases differ: a false
    // body is then true of all of nothing.)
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
  // The memo lives for this call: the nodes it names are alive throughout,
  // which a memo kept by address across calls could not know.
  llvm::DenseMap<const LogicExpr *, TermRef> Memo;
  return import(Expr, Memo);
}

TermRef TermContext::import(const LogicExpr *Expr,
                            llvm::DenseMap<const LogicExpr *, TermRef> &Imported) {
  if (!Expr)
    malformed("a null expression");
  if (auto It = Imported.find(Expr); It != Imported.end())
    return It->second;
  // A goal is a long chain `!A1 || (!A2 || ...)`: its operands are gathered
  // along the chain and the connective built once, where building one per
  // link would copy the operands gathered so far each time.
  if (Expr->K == LogicExpr::And || Expr->K == LogicExpr::Or) {
    llvm::SmallVector<TermRef, 16> Operands;
    const LogicExpr *Link = Expr;
    while (true) {
      if (Link->Children.size() != 2 || !Link->Children[0] ||
          !Link->Children[1])
        malformed("an unexpected operand count");
      Operands.push_back(import(Link->Children[0].get(), Imported));
      const LogicExpr *Rest = Link->Children[1].get();
      if (Rest->K != Expr->K || Imported.count(Rest)) {
        Operands.push_back(import(Rest, Imported));
        break;
      }
      Link = Rest;
    }
    TermRef Chain = connective(Expr->K, Operands);
    Imported[Expr] = Chain;
    return Chain;
  }
  llvm::SmallVector<TermRef, 4> Children;
  for (const LogicExprRef &Child : Expr->Children)
    Children.push_back(import(Child.get(), Imported));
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
    if (Expr->Children.empty() || !Expr->Children.back())
      malformed("a quantifier");
    LogicSort Sort = LogicSort::mathematicalInteger();
    llvm::SmallPtrSet<const LogicExpr *, 16> Visited;
    binderSort(Expr->Children.back().get(), Expr->Binder, Sort, Visited);
    llvm::SmallVector<TermRef, 2> Patterns;
    for (const LogicExprRef &Pattern : Expr->Patterns)
      Patterns.push_back(import(Pattern.get(), Imported));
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
  // A pattern over several variables fits no single quantifier of the nest
  // (given to the innermost, it kept the solver from using the fact at
  // all), so a nest carries none and the solver chooses.
  if (Binders.size() == 1)
    for (llvm::ArrayRef<TermRef> Set : T->triggers())
      if (!Set.empty()) {
        for (TermRef Pattern : Set)
          Inner->Patterns.push_back(lowerShared(Pattern));
        break;
      }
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
