//===--- Passivize.h - Layer 1 to passive SSA IR ----------------*- C++ -*-===//
#ifndef LLVM_CLANG_VERIFY_TRANSFORM_PASSIVIZE_H
#define LLVM_CLANG_VERIFY_TRANSFORM_PASSIVIZE_H

#include "../IR/SourceSpan.h"
#include "../IR/VStmt.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include <map>
#include <set>

namespace clang {
namespace verify {

using FunctionMap = std::map<std::string, const VFunction *>;

struct PassiveStmt {
  enum Kind { Assume, Assert };
  Kind K = Assume;
  ProofObligationKind ProofKind = ProofObligationKind::Assertion;
  std::unique_ptr<VExpr> Cond;
  /// For an unsupported obligation: what the verifier does not model here.
  std::string Note;
  uint64_t TraceEventCount = 0;
  /// The first assumption of a trusted callee's postcondition: the callee,
  /// how many clauses its postcondition has, the call, and the path
  /// condition under which it runs.
  std::string TrustedCallee;
  unsigned PostClauses = 0;
  SourceLocation CallLoc;
  std::unique_ptr<VExpr> CallGuard;
  /// An assumption true at every value of every variable (a proved spec
  /// postcondition or unfolding, a frame of a spec's reads), not a premise
  /// of the function's claim. Unmarked assumptions are premises.
  bool Theorem = false;
  /// For an assumption: where it comes from (`pre`, `call:f`, `inv`, ...),
  /// which names its hypothesis in a readable goal.
  std::string Origin;
  /// For a definition: the path condition this names. Cond is its value,
  /// not a fact; every later use of the name means that value, so a
  /// statement under a branch refers to its condition without repeating it.
  std::string Defines;
  /// For a check: what it checks in the source, apart from the path
  /// condition it is under (an operator, a clause; the call for a callee's
  /// clause), and for a callee's clause, the clause where the callee states
  /// it. Diagnostics only.
  SourceSpan Focus;
  SourceSpan Clause;
};

/// A goal checked in the final state.
struct PassiveExitAssert {
  ProofObligationKind ProofKind = ProofObligationKind::Postcondition;
  std::unique_ptr<VExpr> Cond;
  /// What an unsupported obligation stands for.
  std::string Note = {};
  /// Where the check is reported and identified, when that is not its
  /// condition: the clause, for a check that the clause is defined.
  SourceSpan Anchor = {};
};

enum class PassiveTraceKind {
  Branch,
  Call,
  Loop,
  HeapWrite,
  Allocation,
  LifetimeEnd,
  Deallocation,
  Return
};

struct PassiveTraceValue {
  std::string Label;
  std::unique_ptr<VExpr> Value;
};

struct PassiveTraceEvent {
  PassiveTraceKind Kind = PassiveTraceKind::Branch;
  std::string Message;
  SourceLocation Loc;
  SourceLocation EndLoc;
  std::unique_ptr<VExpr> Guard;
  std::vector<PassiveTraceValue> Values;
};

struct PassiveModelVariable {
  std::string DisplayName;
  VType Type;
  SourceLocation Loc;
  SourceLocation EndLoc;
  bool Reference = false;
  /// The path condition where this version is defined, null on every path.
  /// Elsewhere it equals the version before it, so only where the condition
  /// holds is it a value the variable takes.
  std::shared_ptr<const VExpr> Guard;
};

/// What a construction for a program built past its function's limit
/// (NodeBudget), where it stopped: the program is incomplete, and building
/// its module is an ObligationSizeError with this instead.
struct PassiveOversize {
  std::string What;
  uint64_t Nodes = 0;
  uint64_t Limit = 0;
  std::string Advice;
};

/// The facts about the specs a program applies, each spec's postconditions
/// and definitions at its applications, passed \p Budget.
PassiveOversize specFactsOversize(const NodeBudget &Budget);

struct PassiveProgram {
  std::string FunctionName;
  std::string FunctionIdentity;
  std::vector<std::unique_ptr<PassiveStmt>> Stmts;
  std::vector<std::unique_ptr<VExpr>> EntryAssumes;
  /// Set when a construction for the program passed the node limit.
  std::optional<PassiveOversize> TooLarge;
  /// How many leading EntryAssumes are the function's own preconditions.
  size_t PreconditionCount = 0;
  /// Where each of EntryAssumes comes from, as PassiveStmt::Origin.
  std::vector<std::string> EntryOrigins;
  /// Each behavior's assumption in the entry state.
  std::vector<std::pair<std::string, std::unique_ptr<VExpr>>> BehaviorAssumes;
  std::vector<PassiveExitAssert> ExitAsserts;
  /// For a proof function: its postconditions as asserted, and the variables
  /// of its entry state. With EntryAssumes they state what its verification
  /// proves (ObligationModule::Contract).
  std::vector<std::unique_ptr<VExpr>> ContractConclusions;
  std::set<std::string> EntryVariables;
  std::string ResultVarName;
  std::string OldHeapName;
  /// Explicitly declared heap-array SSA variables. Backends must not infer
  /// array sorts from generated variable spellings.
  std::set<std::string> HeapVariables;
  /// The specs whose postconditions, and the inductive predicates whose
  /// unfoldings, the program assumes at their applications: what its proof
  /// rests on besides definitions and contracts.
  std::set<std::string> AssumedPosts;
  std::set<std::string> AssumedUnfoldings;
  /// The specs of the function's cluster whose postconditions it assumes
  /// only where their measure is below its own: the induction hypothesis.
  std::set<std::string> InductivePosts;
  /// Exact source identity for SSA variables eligible for counterexample
  /// presentation. Generated temporaries are deliberately absent.
  std::map<std::string, PassiveModelVariable> ModelVariables;
  std::vector<PassiveTraceEvent> TraceEvents;
  /// Spec registry + per-enclosing-function reveal/hide (for Z3 axiom
  /// emission).
  FunctionMap SpecFunctions;
  std::map<std::string, unsigned> SpecFuel;
  std::set<std::string> HiddenSpecs;
  std::set<std::string> RevealedSpecs;
  VIntMode CallerIntMode = VIntMode::Machine;
};

std::unique_ptr<VExpr> cloneAtEntryState(const VExpr *E);

/// Restricts the axiom of a choice at an application to where a module may
/// assume it.
using ChoiceGuard = llvm::function_ref<std::unique_ptr<VExpr>(
    std::unique_ptr<VExpr> Axiom, const VFunction &Choice,
    const VSpecCallExpr &Call)>;

/// Appends to \p Facts the axioms of every choice a fact from \p From on
/// applies, read in the application's memory and quantified as it is, and
/// so on for the choices those axioms apply: a choice is a value its axioms
/// allow. \p Seen keys the applications that already have them.
void addChoiceAxioms(std::vector<std::unique_ptr<PassiveStmt>> &Facts,
                     size_t From, const FunctionMap &FnMap,
                     std::set<std::string> &Seen, bool Theorem,
                     ChoiceGuard Guard = nullptr);

class Passivizer {
  FunctionMap FnMap;
  unsigned UnfoldingDepth = 1;
  bool UnfoldingFuel = true;

public:
  void setFunctionMap(FunctionMap Map) { FnMap = std::move(Map); }
  /// How many levels each inductive predicate is unfolded at the
  /// applications a function names, unless reveal_with_fuel asks for more
  /// and \p WithFuel heeds it.
  void setUnfoldingDepth(unsigned Depth, bool WithFuel = true) {
    UnfoldingDepth = Depth;
    UnfoldingFuel = WithFuel;
  }
  PassiveProgram run(const VFunction &Fn);
  /// The well-formedness check of Fn's contract: its written preconditions,
  /// in order, are defined where those before them hold, and so are its
  /// postconditions in every state it may return in when its body is not
  /// verified. It asserts nothing when every clause is total.
  PassiveProgram contract(const VFunction &Fn);
};

/// Sets what callers read of each function's body, from the bodies of all of
/// them: VFunction::LendableScalarParams, LendableRecordParams, MayWriteHeap,
/// and ReturnedPointers.
void inferBodySummaries(std::vector<std::unique_ptr<VFunction>> &Functions);

} // namespace verify
} // namespace clang

#endif