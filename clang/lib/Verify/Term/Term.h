//===--- Term.h - Shared, normalised logic terms ----------------*- C++ -*-===//
//
// One immutable term per distinct meaning-bearing shape: equal terms are the
// same node, so equality is a pointer comparison and a term is stored once
// however often it is used. Constructors apply only rewrites that hold in
// every model of the term's sort.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_VERIFY_TERM_TERM_H
#define LLVM_CLANG_VERIFY_TERM_TERM_H

#include "../Backend/Obligation.h"
#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/FoldingSet.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Allocator.h"
#include "llvm/Support/StringSaver.h"
#include <cstdint>
#include <memory>

namespace clang {
namespace verify {

class Term;
class TermContext;
using TermRef = const Term *;

/// Whether the solver's instantiation depth limit applies to a quantifier:
/// not to the ones the verifier generates to chain (definitions, frames).
enum class QuantifierWeight : uint8_t { User, Structural };

struct TermBinder {
  /// Interned in the term's context.
  llvm::StringRef Name;
  LogicSort Sort;
};

/// A node of the term graph. Its kinds, sorts, and child layout are those of
/// LogicExpr, which gives its meaning; a quantifier may bind several
/// variables and carry alternative trigger sets.
class Term : public llvm::FoldingSetNode {
public:
  LogicExpr::Kind kind() const { return K; }
  const LogicSort &sort() const { return Sort; }
  /// Creation order within the context: a deterministic order of terms.
  unsigned id() const { return Id; }
  llvm::ArrayRef<TermRef> children() const { return Children; }
  TermRef child(unsigned I) const { return Children[I]; }
  /// IntLit: canonical decimal. Var: name. SpecCall: callee.
  llvm::StringRef text() const { return Text; }
  LogicOverflowOp overflowOp() const { return OverflowOp; }
  LogicCollectionOp collectionOp() const { return CollectionOp; }
  llvm::ArrayRef<TermBinder> binders() const { return Binders; }
  llvm::ArrayRef<llvm::ArrayRef<TermRef>> triggers() const { return Triggers; }
  QuantifierWeight weight() const { return Weight; }

  bool isTrue() const { return K == LogicExpr::True; }
  bool isFalse() const { return K == LogicExpr::False; }
  bool isLiteral() const { return K == LogicExpr::IntLit; }
  bool isQuantifier() const {
    return K == LogicExpr::Forall || K == LogicExpr::Exists;
  }

  void Profile(llvm::FoldingSetNodeID &ID) const;

private:
  friend class TermContext;
  Term() = default;

  LogicExpr::Kind K = LogicExpr::True;
  LogicSort Sort;
  unsigned Id = 0;
  llvm::ArrayRef<TermRef> Children;
  llvm::StringRef Text;
  LogicOverflowOp OverflowOp = LogicOverflowOp::Add;
  LogicCollectionOp CollectionOp = LogicCollectionOp::SeqEmpty;
  llvm::ArrayRef<TermBinder> Binders;
  llvm::ArrayRef<llvm::ArrayRef<TermRef>> Triggers;
  QuantifierWeight Weight = QuantifierWeight::User;
};

/// Owns and uniques terms. Not thread-safe: one context per verified
/// function, as each function is verified as its own task.
class TermContext {
public:
  /// Without \p Normalise every constructor builds the term as written;
  /// tests compare the two.
  explicit TermContext(bool Normalise = true);
  TermContext(const TermContext &) = delete;
  TermContext &operator=(const TermContext &) = delete;

  TermRef trueTerm() const { return True; }
  TermRef falseTerm() const { return False; }
  TermRef boolean(bool Value) const { return Value ? True : False; }
  /// \p Decimal is an optional '-' and digits.
  TermRef literal(llvm::StringRef Decimal, const LogicSort &Sort);
  TermRef literal(int64_t Value, const LogicSort &Sort);
  TermRef variable(llvm::StringRef Name, const LogicSort &Sort);

  /// Any kind without a payload, with LogicExpr's child layout.
  TermRef make(LogicExpr::Kind K, const LogicSort &Sort,
               llvm::ArrayRef<TermRef> Children);
  TermRef notTerm(TermRef Operand);
  TermRef andTerm(llvm::ArrayRef<TermRef> Operands);
  TermRef orTerm(llvm::ArrayRef<TermRef> Operands);
  TermRef implies(TermRef Premise, TermRef Conclusion);
  TermRef ite(TermRef Condition, TermRef Then, TermRef Else);
  TermRef equal(TermRef Left, TermRef Right);

  TermRef specCall(llvm::StringRef Callee, const LogicSort &Sort,
                   llvm::ArrayRef<TermRef> Arguments);
  TermRef collection(LogicCollectionOp Op, const LogicSort &Sort,
                     llvm::ArrayRef<TermRef> Operands);
  TermRef noOverflow(LogicOverflowOp Op, llvm::ArrayRef<TermRef> Operands);
  /// \p Children is the body, or a lower bound, an upper bound, and the body
  /// for a single binder ranging over [lower, upper).
  TermRef quantifier(LogicExpr::Kind K, llvm::ArrayRef<TermBinder> Binders,
                     llvm::ArrayRef<TermRef> Children,
                     llvm::ArrayRef<llvm::ArrayRef<TermRef>> Triggers = {},
                     QuantifierWeight Weight = QuantifierWeight::User);

  /// The term \p Expr denotes. Its source locations and premise labels are
  /// not part of a term.
  TermRef import(const LogicExpr *Expr);
  /// \p T as a LogicExpr whose shared subterms are shared nodes. A
  /// quantifier over several variables becomes nested ones, and only its
  /// first trigger set is kept, until the adapters take both.
  std::unique_ptr<LogicExpr> lower(TermRef T);

  unsigned size() const { return NextId; }
  llvm::StringRef intern(llvm::StringRef Text) { return Strings.save(Text); }

private:
  TermRef unique(Term &Proto);
  TermRef raw(LogicExpr::Kind K, const LogicSort &Sort,
              llvm::ArrayRef<TermRef> Children);
  TermRef connective(LogicExpr::Kind K, llvm::ArrayRef<TermRef> Operands);
  TermRef comparison(LogicExpr::Kind K, TermRef Left, TermRef Right);
  TermRef arithmetic(LogicExpr::Kind K, const LogicSort &Sort,
                     llvm::ArrayRef<TermRef> Children);
  LogicExprRef lowerShared(TermRef T);
  std::unique_ptr<LogicExpr> lowerNode(TermRef T);

  bool Normalise;
  llvm::BumpPtrAllocator Allocator;
  llvm::UniqueStringSaver Strings;
  llvm::FoldingSet<Term> Terms;
  unsigned NextId = 0;
  TermRef True = nullptr;
  TermRef False = nullptr;
  llvm::DenseMap<const LogicExpr *, TermRef> Imported;
  llvm::DenseMap<TermRef, LogicExprRef> Lowered;
};

} // namespace verify
} // namespace clang

#endif
