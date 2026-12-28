//===- TermTest.cpp - Shared, normalised logic terms ----------------------===//
//
// Equal terms are one node. The rewrites the constructors apply to
// quantifier-free boolean and integer terms are proved by the solver on
// random terms (the term as normalised equals the term as written); the
// other rules, identity, and conversion have tests of their own.
//
//===----------------------------------------------------------------------===//

#include "Term/Term.h"
#include "Backend/LogicTerms.h"
#include "Backend/VerifyBackend.h"
#include "gtest/gtest.h"
#include <random>

using namespace clang::verify;

namespace {

const LogicSort Bool = LogicSort::boolSort();
const LogicSort Int = LogicSort::mathematicalInteger(64, true);
const LogicSort I32 = LogicSort::bitVector(32, true);
const LogicSort U8 = LogicSort::bitVector(8, false);

VerifyStatus prove(std::unique_ptr<LogicExpr> Goal) {
  ObligationModule M;
  M.FunctionName = M.FunctionIdentity = "term_oracle";
  auto Negation = [&] {
    auto Not = std::make_unique<LogicExpr>(LogicExpr::Not);
    Not->Sort = LogicSort::boolSort();
    Not->Children.push_back(LogicExprRef(cloneLogicExpr(Goal.get()).release()));
    return Not;
  };
  Obligation Item;
  Item.Id = "oracle";
  Item.Goal = cloneLogicExpr(Goal.get());
  Item.CounterexampleQuery = Negation();
  M.Obligations.push_back(std::move(Item));
  M.CounterexampleQuery = Negation();
  M.CorrectnessGoal = std::move(Goal);
  auto Features = validateObligationModule(M);
  if (!Features) {
    ADD_FAILURE() << llvm::toString(Features.takeError());
    return VerifyStatus::Unresolved;
  }
  M.RequiredFeatures = *Features;
  BackendExecutionOptions Execution;
  Execution.SolverTimeoutMs = 60000;
  auto Backend = createVerifyBackend(BackendKind::Z3, nullptr, 0, Execution);
  return Backend->verify(M).Status;
}

TEST(TermTest, EqualTermsAreOneNode) {
  TermContext C;
  TermRef X = C.variable("x", Int), Y = C.variable("y", Int);
  EXPECT_EQ(X, C.variable("x", Int));
  EXPECT_NE(X, Y);
  EXPECT_NE(X, C.variable("x", I32));
  EXPECT_EQ(C.make(LogicExpr::Add, Int, {X, Y}),
            C.make(LogicExpr::Add, Int, {X, Y}));
  EXPECT_NE(C.make(LogicExpr::Add, Int, {X, Y}),
            C.make(LogicExpr::Add, Int, {Y, X}));
  EXPECT_EQ(C.literal("007", Int), C.literal(7, Int));
  EXPECT_EQ(C.literal("-0", Int), C.literal(0, Int));
  EXPECT_NE(C.literal(7, Int), C.literal(7, I32));
  EXPECT_EQ(C.specCall("f", Int, {X}), C.specCall("f", Int, {X}));
  EXPECT_NE(C.specCall("f", Int, {X}), C.specCall("g", Int, {X}));
  unsigned Before = C.size();
  C.make(LogicExpr::Add, Int, {X, Y});
  EXPECT_EQ(Before, C.size());
}

TEST(TermTest, QuantifiersDifferByTriggersAndWeight) {
  TermContext C;
  TermRef K = C.variable("k", Int);
  TermRef F = C.specCall("f", Int, {K}), G = C.specCall("g", Int, {K});
  TermRef Body = C.make(LogicExpr::Le, Bool, {F, G});
  TermBinder Binder{"k", Int};
  llvm::ArrayRef<TermRef> ByF = F, ByG = G;
  TermRef Plain = C.quantifier(LogicExpr::Forall, Binder, Body);
  EXPECT_EQ(Plain, C.quantifier(LogicExpr::Forall, Binder, Body));
  TermRef WithF = C.quantifier(LogicExpr::Forall, Binder, Body, ByF);
  EXPECT_NE(Plain, WithF);
  EXPECT_NE(WithF, C.quantifier(LogicExpr::Forall, Binder, Body, ByG));
  EXPECT_NE(WithF, C.quantifier(LogicExpr::Forall, Binder, Body, ByF,
                                QuantifierWeight::Structural));
  EXPECT_EQ(C.trueTerm(),
            C.quantifier(LogicExpr::Forall, Binder, C.trueTerm()));
  EXPECT_EQ(C.falseTerm(),
            C.quantifier(LogicExpr::Exists, Binder, C.falseTerm()));
  // A bounded existential with a true body says its range is not empty.
  TermRef Bounded = C.quantifier(LogicExpr::Exists, Binder,
                                 {C.literal(0, Int), K, C.trueTerm()});
  EXPECT_TRUE(Bounded->isQuantifier());
}

TEST(TermTest, Rewrites) {
  TermContext C;
  TermRef T = C.trueTerm(), F = C.falseTerm();
  TermRef P = C.variable("p", Bool), Q = C.variable("q", Bool);
  TermRef X = C.variable("x", Int), A = C.variable("a", I32);
  EXPECT_EQ(P, C.notTerm(C.notTerm(P)));
  EXPECT_EQ(P, C.andTerm({T, P, P}));
  EXPECT_EQ(F, C.andTerm({P, Q, C.notTerm(P)}));
  EXPECT_EQ(T, C.orTerm({C.notTerm(Q), P, Q}));
  EXPECT_EQ(C.andTerm({P, Q}), C.andTerm({C.andTerm({P, Q}), P}));
  EXPECT_EQ(T, C.andTerm({}));
  EXPECT_EQ(F, C.orTerm({}));
  EXPECT_EQ(T, C.implies(P, P));
  EXPECT_EQ(C.notTerm(P), C.ite(P, F, T));
  EXPECT_EQ(X, C.ite(P, X, X));
  EXPECT_EQ(T, C.equal(A, A));
  EXPECT_EQ(F, C.make(LogicExpr::Lt, Bool, {A, A}));
  EXPECT_EQ(T, C.make(LogicExpr::Lt, Bool,
                      {C.literal(-3, Int), C.literal(2, Int)}));
  EXPECT_EQ(C.literal("36893488147419103232", Int),
            C.make(LogicExpr::Mul, Int,
                   {C.literal("18446744073709551616", Int), C.literal(2, Int)}));
  EXPECT_EQ(C.literal(-5, Int),
            C.make(LogicExpr::Sub, Int, {C.literal(-2, Int), C.literal(3, Int)}));
  EXPECT_EQ(C.literal(9, Int), C.make(LogicExpr::Neg, Int, {C.literal(-9, Int)}));
  EXPECT_EQ(A, C.make(LogicExpr::Add, I32, {A, C.literal(0, I32)}));
  EXPECT_EQ(C.literal(0, I32), C.make(LogicExpr::Sub, I32, {A, A}));
  EXPECT_EQ(C.literal(0, I32),
            C.make(LogicExpr::Mul, I32, {C.literal(0, I32), A}));
  // Machine literals are not folded: their ranges belong to the adapters.
  TermRef Sum = C.make(LogicExpr::Add, I32,
                       {C.literal(2147483647, I32), C.literal(1, I32)});
  EXPECT_EQ(LogicExpr::Add, Sum->kind());
  EXPECT_EQ(LogicExpr::Lt, C.make(LogicExpr::Lt, Bool,
                                  {C.literal(1, I32), C.literal(2, I32)})
                               ->kind());
  // A neutral element of another sort is not one.
  EXPECT_EQ(LogicExpr::Add,
            C.make(LogicExpr::Add, Int, {X, C.literal(0, I32)})->kind());
}

TEST(TermTest, LoweringSharesAndImportReturnsTheTerm) {
  TermContext C;
  TermRef X = C.variable("x", Int);
  TermRef Big = C.make(LogicExpr::Mul, Int, {X, X});
  TermRef Goal = C.make(LogicExpr::Le, Bool,
                        {C.make(LogicExpr::Add, Int, {Big, Big}),
                         C.make(LogicExpr::Add, Int, {Big, X})});
  std::unique_ptr<LogicExpr> Lowered = C.lower(Goal);
  EXPECT_EQ(Lowered->Children[0]->Children[0].get(),
            Lowered->Children[0]->Children[1].get());
  EXPECT_EQ(Lowered->Children[0]->Children[0].get(),
            Lowered->Children[1]->Children[0].get());
  EXPECT_EQ(Goal, C.import(Lowered.get()));

  TermBinder Two[] = {{"i", Int}, {"j", Int}};
  TermRef I = C.variable("i", Int), J = C.variable("j", Int);
  TermRef Body = C.make(LogicExpr::Eq, Bool,
                        {C.make(LogicExpr::Add, Int, {I, J}),
                         C.make(LogicExpr::Add, Int, {J, I})});
  std::unique_ptr<LogicExpr> Nested =
      C.lower(C.quantifier(LogicExpr::Forall, Two, Body));
  EXPECT_EQ("i", Nested->Binder);
  ASSERT_EQ(1u, Nested->Children.size());
  EXPECT_EQ("j", Nested->Children[0]->Binder);
  EXPECT_EQ(VerifyStatus::Verified, prove(std::move(Nested)));
}

/// Builds the same random term in a normalising and a plain context.
class Generator {
public:
  Generator(TermContext &Normal, TermContext &Plain, unsigned Seed)
      : Contexts{&Normal, &Plain}, Random(Seed) {}

  struct Pair {
    TermRef T[2];
  };

  Pair boolean(unsigned Depth) {
    unsigned Choice = Depth == 0 ? pick(4) : 4 + pick(11);
    switch (Choice) {
    case 0:
      return constant(true);
    case 1:
      return constant(false);
    case 2:
    case 3:
      return variable(pick(2) ? "p" : "q", Bool);
    case 4:
      return apply(LogicExpr::Not, Bool, {boolean(Depth - 1)});
    case 5:
    case 6: {
      std::vector<Pair> Operands;
      for (unsigned I = 0, N = 2 + pick(3); I != N; ++I)
        Operands.push_back(boolean(Depth - 1));
      return apply(Choice == 5 ? LogicExpr::And : LogicExpr::Or, Bool,
                   Operands);
    }
    case 7:
      return apply(LogicExpr::Ite, Bool,
                   {boolean(Depth - 1), boolean(Depth - 1), boolean(Depth - 1)});
    case 8:
      return apply(LogicExpr::Eq, Bool, {boolean(Depth - 1), boolean(Depth - 1)});
    case 9:
    case 10:
    case 11: {
      // Drawn in a statement of its own: arguments are evaluated in no
      // specified order.
      LogicExpr::Kind Kind = comparison();
      return apply(Kind, Bool, {integer(Depth - 1), integer(Depth - 1)});
    }
    default: {
      LogicExpr::Kind Kind = comparison();
      return apply(Kind, Bool, {machine(Depth - 1), machine(Depth - 1)});
    }
    }
  }

  Pair integer(unsigned Depth) { return number(Depth, Int, "x", "y"); }
  Pair machine(unsigned Depth) { return number(Depth, I32, "a", "b"); }

private:
  // The same on every host: a distribution's results are not specified.
  unsigned pick(unsigned N) { return Random() % N; }

  LogicExpr::Kind comparison() {
    static const LogicExpr::Kind Kinds[] = {LogicExpr::Eq, LogicExpr::Ne,
                                            LogicExpr::Lt, LogicExpr::Le,
                                            LogicExpr::Gt, LogicExpr::Ge};
    return Kinds[pick(6)];
  }

  Pair constant(bool Value) {
    return {{Contexts[0]->boolean(Value), Contexts[1]->boolean(Value)}};
  }

  Pair variable(const char *Name, const LogicSort &Sort) {
    return {{Contexts[0]->variable(Name, Sort),
             Contexts[1]->variable(Name, Sort)}};
  }

  Pair apply(LogicExpr::Kind K, const LogicSort &Sort,
             const std::vector<Pair> &Operands) {
    Pair Result;
    for (unsigned Side = 0; Side != 2; ++Side) {
      std::vector<TermRef> Children;
      for (const Pair &Operand : Operands)
        Children.push_back(Operand.T[Side]);
      Result.T[Side] = Contexts[Side]->make(K, Sort, Children);
    }
    return Result;
  }

  Pair number(unsigned Depth, const LogicSort &Sort, const char *First,
              const char *Second) {
    unsigned Choice = Depth == 0 ? pick(4) : 4 + pick(6);
    switch (Choice) {
    case 0:
    case 1: {
      // Sums and products of these carry past their own widths.
      static const int64_t Values[] = {0,   1,          -1,          2,
                                       7,   -8,         9,           127,
                                       255, 2147483647, -2147483647, 65536};
      int64_t Value = Values[pick(12)];
      return {{Contexts[0]->literal(Value, Sort),
               Contexts[1]->literal(Value, Sort)}};
    }
    case 2:
      return variable(First, Sort);
    case 3:
      return variable(Second, Sort);
    case 4:
      return apply(LogicExpr::Neg, Sort, {number(Depth - 1, Sort, First, Second)});
    case 5:
      return apply(LogicExpr::Ite, Sort,
                   {boolean(Depth - 1), number(Depth - 1, Sort, First, Second),
                    number(Depth - 1, Sort, First, Second)});
    default: {
      static const LogicExpr::Kind Kinds[] = {LogicExpr::Add, LogicExpr::Sub,
                                              LogicExpr::Mul, LogicExpr::Add};
      return apply(Kinds[Choice - 6], Sort,
                   {number(Depth - 1, Sort, First, Second),
                    number(Depth - 1, Sort, First, Second)});
    }
    }
  }

  TermContext *Contexts[2];
  std::mt19937 Random;
};

TEST(TermTest, RewritesAreProved) {
  unsigned Rewritten = 0;
  for (unsigned Seed = 0; Seed != 400; ++Seed) {
    TermContext Normal, Plain(/*Normalise=*/false);
    Generator G(Normal, Plain, Seed);
    Generator::Pair Pair = G.boolean(1 + Seed % 4);
    std::unique_ptr<LogicExpr> AsNormalised = Normal.lower(Pair.T[0]);
    std::unique_ptr<LogicExpr> AsWritten = Plain.lower(Pair.T[1]);
    if (logicEqual(AsNormalised.get(), AsWritten.get()))
      continue;
    ++Rewritten;
    auto Goal = std::make_unique<LogicExpr>(LogicExpr::Eq);
    Goal->Sort = Bool;
    Goal->Children.push_back(LogicExprRef(AsNormalised.release()));
    Goal->Children.push_back(LogicExprRef(AsWritten.release()));
    std::string Written = logicKey(Goal->Children[1].get());
    EXPECT_EQ(VerifyStatus::Verified, prove(std::move(Goal)))
        << "seed " << Seed << ": " << Written;
  }
  // The generator must reach the rewrites for the proofs to mean anything.
  EXPECT_GT(Rewritten, 150u);
}

TEST(TermTest, IllSortedTermsAreKeptAsWritten) {
  TermContext C;
  const LogicSort I8 = LogicSort::bitVector(8, true);
  TermRef A = C.variable("a", I32), X = C.variable("x", Int);
  TermRef P = C.variable("p", Bool);
  // Each would be a well-sorted term if rewritten, and the validator
  // rejects it as written.
  TermRef Narrow = C.make(LogicExpr::Neg, I32, {C.make(LogicExpr::Neg, I8, {A})});
  EXPECT_EQ(LogicExpr::Neg, Narrow->kind());
  EXPECT_EQ(LogicExpr::Not, C.notTerm(C.notTerm(X))->kind());
  EXPECT_EQ(LogicExpr::Lt, C.make(LogicExpr::Lt, Bool, {P, P})->kind());
  EXPECT_EQ(LogicExpr::And, C.andTerm({C.trueTerm(), X, P})->kind());
  EXPECT_EQ(LogicExpr::Ite, C.make(LogicExpr::Ite, Int, {X, X, X})->kind());
  // A zero of another sort on either side is not a neutral element.
  TermRef Pointer = C.literal(0, LogicSort::pointer());
  EXPECT_EQ(LogicExpr::Add,
            C.make(LogicExpr::Add, LogicSort::pointer(), {Pointer, X})->kind());
  EXPECT_EQ(LogicExpr::Mul,
            C.make(LogicExpr::Mul, Int, {C.literal(1, I32), X})->kind());
  EXPECT_EQ(LogicExpr::Add,
            C.make(LogicExpr::Add, Int, {C.literal(0, I32), X})->kind());
}

TEST(TermTest, PayloadsAreIdentityAndSurviveConversion) {
  TermContext C;
  TermRef X = C.variable("x", Int), Y = C.variable("y", Int);
  const LogicSort Seq = LogicSort::collection(LogicSortKind::Seq);
  TermRef S = C.variable("s", Seq);
  TermRef Length = C.collection(LogicCollectionOp::SeqLength, Int, {S});
  TermRef Index = C.collection(LogicCollectionOp::SeqIndex, Int, {S, X});
  EXPECT_NE(Index, C.collection(LogicCollectionOp::SeqSubrange, Int, {S, X}));
  TermRef AddFits = C.noOverflow(LogicOverflowOp::Add, {X, Y});
  EXPECT_NE(AddFits, C.noOverflow(LogicOverflowOp::Mul, {X, Y}));
  TermRef K = C.variable("k", Int);
  TermRef Read = C.collection(LogicCollectionOp::SeqIndex, Int, {S, K});
  TermRef Call = C.specCall("f", Int, {K, Length});
  llvm::ArrayRef<TermRef> ByRead = Read;
  TermRef All = C.quantifier(LogicExpr::Forall, TermBinder{"k", Int},
                             {C.literal(0, Int), Length,
                              C.make(LogicExpr::Le, Bool, {Read, Call})},
                             ByRead);
  EXPECT_NE(All, C.quantifier(LogicExpr::Forall, TermBinder{"j", Int},
                              All->children(), ByRead));
  EXPECT_NE(All, C.quantifier(LogicExpr::Exists, TermBinder{"k", Int},
                              All->children(), ByRead));
  TermRef Big = C.literal("340282366920938463463374607431768211456", Int);
  for (TermRef T : {Index, AddFits, All, Big,
                    C.make(LogicExpr::Div, Int, {X, Y}),
                    C.orTerm({AddFits, All, C.make(LogicExpr::Lt, Bool, {X, Big})})}) {
    std::unique_ptr<LogicExpr> Lowered = C.lower(T);
    EXPECT_EQ(T, C.import(Lowered.get())) << logicKey(Lowered.get());
  }
  std::unique_ptr<LogicExpr> Lowered = C.lower(All);
  ASSERT_EQ(1u, Lowered->Patterns.size());
  EXPECT_EQ(LogicExpr::Collection, Lowered->Patterns[0]->K);
  EXPECT_EQ(LogicCollectionOp::SeqIndex, Lowered->Patterns[0]->CollectionOp);
}

TEST(TermTest, ImportDoesNotRememberAddresses) {
  TermContext C;
  TermRef X = C.variable("x", Int), Y = C.variable("y", Int);
  TermRef Sum = C.make(LogicExpr::Add, Int, {X, Y});
  TermRef Product = C.make(LogicExpr::Mul, Int, {X, Y});
  // A second expression at the address of a first that is gone.
  for (int Round = 0; Round != 200; ++Round) {
    EXPECT_EQ(Sum, C.import(C.lower(Sum).get()));
    EXPECT_EQ(Product, C.import(C.lower(Product).get()));
  }
}

TEST(TermTest, RangesAndFoldingBounds) {
  TermContext C;
  TermRef K = C.variable("k", Int);
  // Over an empty range a false body holds of everything and a true body
  // of nothing.
  EXPECT_TRUE(C.quantifier(LogicExpr::Forall, TermBinder{"k", Int},
                           {C.literal(0, Int), C.literal(0, Int), C.falseTerm()})
                  ->isQuantifier());
  EXPECT_EQ(C.literal(18, Int),
            C.make(LogicExpr::Add, Int, {C.literal(9, Int), C.literal(9, Int)}));
  EXPECT_EQ(C.literal(-18, Int),
            C.make(LogicExpr::Sub, Int, {C.literal(-9, Int), C.literal(9, Int)}));
  // A product too long for a module's numerals is left as a product.
  TermRef Huge = C.literal("1" + std::string(1000, '0'), Int);
  EXPECT_EQ(LogicExpr::Mul, C.make(LogicExpr::Mul, Int, {Huge, Huge})->kind());
  EXPECT_TRUE(C.make(LogicExpr::Add, Int, {Huge, Huge})->isLiteral());
  (void)K;
}

TEST(TermTest, ALongGoalImportsInLinearTime) {
  // `!A1 || (!A2 || (... || C))` with 20000 assumptions.
  auto Var = [](const std::string &Name) {
    auto V = std::make_unique<LogicExpr>(LogicExpr::Var);
    V->Sort = Bool;
    V->Name = Name;
    return V;
  };
  LogicExprRef Chain(Var("c").release());
  for (int I = 0; I != 20000; ++I) {
    auto Not = std::make_unique<LogicExpr>(LogicExpr::Not);
    Not->Sort = Bool;
    Not->Children.push_back(LogicExprRef(Var("a" + std::to_string(I)).release()));
    auto Or = std::make_unique<LogicExpr>(LogicExpr::Or);
    Or->Sort = Bool;
    Or->Children.push_back(LogicExprRef(Not.release()));
    Or->Children.push_back(Chain);
    Chain = LogicExprRef(Or.release());
  }
  TermContext C;
  TermRef Goal = C.import(Chain.get());
  EXPECT_EQ(LogicExpr::Or, Goal->kind());
  EXPECT_EQ(20001u, Goal->children().size());
  // One node per variable and negation, and one for the disjunction.
  EXPECT_LT(C.size(), 40010u);
}

TEST(TermTest, ANestCarriesNoTriggers) {
  TermContext C;
  const LogicSort Seq = LogicSort::collection(LogicSortKind::Seq);
  TermRef S = C.variable("s", Seq);
  TermRef I = C.variable("i", Int), J = C.variable("j", Int);
  TermRef AtI = C.collection(LogicCollectionOp::SeqIndex, Int, {S, I});
  TermRef AtJ = C.collection(LogicCollectionOp::SeqIndex, Int, {S, J});
  TermBinder Two[] = {{"i", Int}, {"j", Int}};
  TermRef Pair[] = {AtI, AtJ};
  llvm::ArrayRef<TermRef> Set = Pair;
  TermRef Sorted = C.quantifier(
      LogicExpr::Forall, Two,
      C.implies(C.make(LogicExpr::Le, Bool, {I, J}),
                C.make(LogicExpr::Le, Bool, {AtI, AtJ})),
      Set);
  std::unique_ptr<LogicExpr> Nested = C.lower(Sorted);
  EXPECT_TRUE(Nested->Patterns.empty());
  ASSERT_EQ(1u, Nested->Children.size());
  EXPECT_TRUE(Nested->Children[0]->Patterns.empty());
  // The fact is usable: sorted, so s[a] <= s[b] for a <= b.
  TermRef A = C.variable("a", Int), B = C.variable("b", Int);
  TermRef Use = C.implies(
      C.andTerm({Sorted, C.make(LogicExpr::Le, Bool, {A, B})}),
      C.make(LogicExpr::Le, Bool,
             {C.collection(LogicCollectionOp::SeqIndex, Int, {S, A}),
              C.collection(LogicCollectionOp::SeqIndex, Int, {S, B})}));
  EXPECT_EQ(VerifyStatus::Verified, prove(C.lower(Use)));
}

TEST(TermTest, ASharedBodyIsEncodedForEachRange) {
  // forall k in [0, 4). k / 2 >= 0, true, and forall k in [-3, 0).
  // k / 2 <= -1, false at k = -1 (C++ division truncates). The two share
  // `k / 2`, which is encoded differently where k is known not negative.
  TermContext C;
  TermRef K = C.variable("k", Int);
  TermRef Half = C.make(LogicExpr::Div, Int, {K, C.literal(2, Int)});
  TermBinder Binder{"k", Int};
  TermRef First = C.quantifier(
      LogicExpr::Forall, Binder,
      {C.literal(0, Int), C.literal(4, Int),
       C.make(LogicExpr::Ge, Bool, {Half, C.literal(0, Int)})});
  TermRef Second = C.quantifier(
      LogicExpr::Forall, Binder,
      {C.literal(-3, Int), C.literal(0, Int),
       C.make(LogicExpr::Le, Bool, {Half, C.literal(-1, Int)})});
  EXPECT_EQ(VerifyStatus::Failed, prove(C.lower(C.andTerm({First, Second}))));
  EXPECT_EQ(VerifyStatus::Failed, prove(C.lower(C.andTerm({Second, First}))));
  EXPECT_EQ(VerifyStatus::Verified, prove(C.lower(First)));
}

TEST(TermTest, TheOracleRefutesAWrongRewrite) {
  TermContext C(/*Normalise=*/false);
  TermRef A = C.variable("a", I32);
  // Not a rewrite: a + 1 > a fails where the addition wraps.
  TermRef Wrong = C.make(LogicExpr::Eq, Bool,
                         {C.make(LogicExpr::Gt, Bool,
                                 {C.make(LogicExpr::Add, I32, {A, C.literal(1, I32)}),
                                  A}),
                          C.trueTerm()});
  EXPECT_EQ(VerifyStatus::Failed, prove(C.lower(Wrong)));
  TermRef B = C.variable("b", U8);
  TermRef AlsoWrong = C.make(LogicExpr::Ge, Bool,
                             {C.make(LogicExpr::Sub, U8, {B, C.literal(1, U8)}), B});
  EXPECT_EQ(VerifyStatus::Failed,
            prove(C.lower(C.notTerm(C.notTerm(C.notTerm(AlsoWrong))))));
}

} // namespace
