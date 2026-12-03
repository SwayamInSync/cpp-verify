//===--- SpecInline.h - Inline spec calls with fuel -----------------------===//
#ifndef LLVM_CLANG_VERIFY_TRANSFORM_SPECINLINE_H
#define LLVM_CLANG_VERIFY_TRANSFORM_SPECINLINE_H

#include "../IR/VStmt.h"
#include "Passivize.h"

namespace clang {
namespace verify {

class SpecInliner {
  const FunctionMap &FnMap;
  std::map<std::string, unsigned> Fuel;

public:
  SpecInliner(const FunctionMap &FnMap, std::map<std::string, unsigned> Fuel)
      : FnMap(FnMap), Fuel(std::move(Fuel)) {}

  void prepareFunction(VFunction &Fn);
  /// Keep VSpecCallExpr for Z3 spec-function applications (no definition inlining).
  void prepareFunctionAxiomatic(VFunction &Fn);
  std::unique_ptr<VExpr> inlineExpr(std::unique_ptr<VExpr> E);

  /// Unfold spec body for defining axiom (fuel-limited symbolic expansion).
  /// When KeepLeaves is set, recursive spec calls that are not unfolded further
  /// are kept as uninterpreted applications of the same spec function (used to
  /// build a recursive spec's one-level fuel-parameterized defining axiom)
  /// instead of being replaced by fresh constants.
  std::unique_ptr<VExpr> unfoldDefinition(const VFunction &Spec,
                                          const std::map<std::string, unsigned> &Fuel,
                                          const std::set<std::string> &Hidden,
                                          const std::set<std::string> &Revealed,
                                          unsigned RootFuel,
                                          bool KeepLeaves = false) const;
};

/// Build passive obligations: decreases(callee) < decreases(current) at recursive sites.
PassiveProgram buildDecreasesChecks(const VFunction &Fn, const FunctionMap &FnMap);

bool functionHasRecursiveSpecCall(const VFunction &Fn, const FunctionMap &FnMap);

/// The key substParamsInExpr maps `result` under.
inline constexpr const char *ResultKey = "<result>";

/// The conjunction of \p Spec's postconditions at \p Args, with \p Value as
/// its result and its own heap reads in \p Heap; null when it has none.
std::unique_ptr<VExpr> specPostcondition(
    const VFunction &Spec, const std::vector<std::unique_ptr<VExpr>> &Args,
    const VExpr *Value, SourceLocation Loc, const std::string &Heap = {});

/// What holds at an application of \p Spec: its postconditions and, for an
/// inductive predicate, its unfolding; null when nothing does.
std::unique_ptr<VExpr> specApplicationFacts(
    const VFunction &Spec, const std::vector<std::unique_ptr<VExpr>> &Args,
    const VExpr *Value, SourceLocation Loc, const std::string &Heap = {});

/// The definitions of \p Call's spec that a module gives the solver, at the
/// call's arguments and memory: its body unfolded once, twice, ... as deep as
/// \p Fuel, \p Hidden, and \p Revealed let it (SpecAxioms gives the same
/// levels). Empty for a hidden or uninterpreted spec.
std::vector<std::unique_ptr<VExpr>>
specDefinitionLevels(const VSpecCallExpr &Call, const FunctionMap &FnMap,
                     const std::map<std::string, unsigned> &Fuel,
                     const std::set<std::string> &Hidden,
                     const std::set<std::string> &Revealed);

/// What a member of \p Spec's cluster may use of it at an application: its
/// postconditions and, for a recursive spec, its definition, where
/// \p Spec's measure at \p Args is below \p Measure, the user's measure at
/// entry (the induction hypothesis); null when nothing holds.
std::unique_ptr<VExpr>
specInductionFacts(const VFunction &Spec,
                   const std::vector<std::unique_ptr<VExpr>> &Args,
                   const VExpr *Value, SourceLocation Loc,
                   const std::vector<std::unique_ptr<VExpr>> &Measure,
                   const FunctionMap &FnMap, const std::string &Heap = {});

/// Build passive obligations for a recursive spec whose termination is
/// established on its own: its postconditions hold of its body, by
/// well-founded induction on its measure, with its definition known.
PassiveProgram buildInductionChecks(const VFunction &Fn,
                                    const FunctionMap &FnMap);

/// Build passive obligations for a non-recursive spec: its postconditions
/// hold of its body, assuming those of the specs it calls.
PassiveProgram buildSpecPostChecks(const VFunction &Fn,
                                   const FunctionMap &FnMap);

/// Build passive obligations: every load of a spec with a reads clause, and
/// every range a heap-reading callee reads, lies within its reads ranges.
/// \p Missing names a heap-reading callee without a reads clause.
PassiveProgram buildReadsChecks(const VFunction &Fn, const FunctionMap &FnMap,
                                std::string &Missing);

/// The address lies outside every reads range of \p Spec at \p Args.
std::unique_ptr<VExpr>
addressOutsideReads(const VFunction &Spec,
                    const std::vector<std::unique_ptr<VExpr>> &Args,
                    const VExpr *Address, SourceLocation Loc);

/// The byte range [Lo, Hi) is disjoint from every reads range of \p Spec at
/// \p Args.
std::unique_ptr<VExpr>
regionOutsideReads(const VFunction &Spec,
                   const std::vector<std::unique_ptr<VExpr>> &Args,
                   const VExpr *Lo, const VExpr *Hi, SourceLocation Loc);

/// Every value the condition of the choice applied by \p Call reads, at
/// every value of its binder where it is evaluated, is the same in the
/// memories \p Before and \p After: then so is the choice. Null when the
/// body cannot be followed.
std::unique_ptr<VExpr> choiceReadsAgree(const VFunction &Choice,
                                        const VSpecCallExpr &Call,
                                        const std::string &Before,
                                        const std::string &After,
                                        const FunctionMap &FnMap,
                                        SourceLocation Loc);

/// \p Check, a check of \p Spec, with the user's proof blocks of the kinds
/// \p Kinds run after its assumptions and before its obligations. Within a
/// block, result is the value the body returns, and an application of the
/// spec's recursion cycle assumes its postconditions where the measure is
/// lower.
PassiveProgram
withClauseProofs(PassiveProgram Check, const VFunction &Spec,
                 const std::set<VFunction::ClauseProof::Kind> &Kinds,
                 const FunctionMap &FnMap);

void collectSpecCalls(const VExpr *E, std::vector<const VSpecCallExpr *> &Out);
void collectSpecCallsInFunction(const VFunction &Fn,
                                std::vector<const VSpecCallExpr *> &Out);

/// The `exists` of a lifted choose's axiom, `!exists(k, P) || P(result)`, at
/// the arguments of \p Call; null if the axiom has another shape.
std::unique_ptr<VExpr> choiceWitness(const VFunction &Choice,
                                     const VSpecCallExpr &Call);

std::unique_ptr<VExpr>
substParamsInExpr(const VExpr *E,
                  const std::map<std::string, std::unique_ptr<VExpr>> &Map);

} // namespace verify
} // namespace clang

#endif