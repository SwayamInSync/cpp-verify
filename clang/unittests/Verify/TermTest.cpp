//===- TermTest.cpp - Shared, normalised logic terms ----------------------===//
//
// Equal terms are one node, and every rewrite a constructor applies is
// proved by the solver on random terms: the term as normalised equals the
// term as written.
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
  EXPECT_TRUE(static_cast<bool>(Features))
      << (Features ? "" : llvm::toString(Features.takeError()));
  if (!Features)
    return VerifyStatus::Unresolved;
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
    case 11:
      return apply(comparison(), Bool, {integer(Depth - 1), integer(Depth - 1)});
    default:
      return apply(comparison(), Bool, {machine(Depth - 1), machine(Depth - 1)});
    }
  }

  Pair integer(unsigned Depth) { return number(Depth, Int, "x", "y"); }
  Pair machine(unsigned Depth) { return number(Depth, I32, "a", "b"); }

private:
  unsigned pick(unsigned N) {
    return std::uniform_int_distribution<unsigned>(0, N - 1)(Random);
  }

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
      static const int64_t Values[] = {0, 1, -1, 2, 7, -8};
      int64_t Value = Values[pick(6)];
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
    EXPECT_EQ(VerifyStatus::Verified, prove(std::move(Goal))) << "seed " << Seed;
  }
  // The generator must reach the rewrites for the proofs to mean anything.
  EXPECT_GT(Rewritten, 150u);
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
