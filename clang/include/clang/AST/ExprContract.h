//===--- ExprContract.h - Contract expression AST nodes ---------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// This file defines AST nodes for CppVerify contract expressions:
//   ForallExpr, ExistsExpr, OldExpr, ResultExpr
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_AST_EXPRCONTRACT_H
#define LLVM_CLANG_AST_EXPRCONTRACT_H

#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/Type.h"

namespace clang {

// Forward declaration for serialization friend access.
class ASTStmtReader;

/// The dependence of a quantifier or a choice: its operands', with its own
/// type fixed. In a template, `forall(k, 0, n, p[k] > 0)` over a `T *p` is
/// value-dependent, though it is a bool.
inline ExprDependence binderExprDependence(const Expr *Lo, const Expr *Hi,
                                           const Expr *Body) {
  ExprDependence D = Body ? Body->getDependence() : ExprDependence::None;
  if (Lo)
    D |= Lo->getDependence();
  if (Hi)
    D |= Hi->getDependence();
  return turnTypeToValueDependence(D);
}

/// ForallExpr - Represents a universal quantifier:
///   forall(binder, lo, hi, body)
/// means: for all binder in [lo, hi), body holds; forall(binder, body)
/// quantifies over all integers.
class ForallExpr : public Expr {
  friend class ASTStmtReader;
  SourceLocation ForallLoc;
  SourceLocation LParenLoc;
  SourceLocation RParenLoc;
  VarDecl *BoundVar;
  enum { LO, HI, BODY, NUM_SUBEXPRS };
  Stmt *SubExprs[NUM_SUBEXPRS];

public:
  ForallExpr(SourceLocation ForallLoc, SourceLocation LParenLoc,
             SourceLocation RParenLoc, VarDecl *BoundVar, Expr *Lo, Expr *Hi,
             Expr *Body, QualType BoolTy)
      : Expr(ForallExprClass, BoolTy, VK_PRValue, OK_Ordinary),
        ForallLoc(ForallLoc), LParenLoc(LParenLoc), RParenLoc(RParenLoc),
        BoundVar(BoundVar) {
    SubExprs[LO] = Lo;
    SubExprs[HI] = Hi;
    SubExprs[BODY] = Body;
    setDependence(binderExprDependence(Lo, Hi, Body));
  }

  explicit ForallExpr(EmptyShell Empty) : Expr(ForallExprClass, Empty) {}

  VarDecl *getBoundVar() const { return BoundVar; }
  /// The bounds, or null when the binder ranges over all integers.
  Expr *getLo() const { return cast_or_null<Expr>(SubExprs[LO]); }
  Expr *getHi() const { return cast_or_null<Expr>(SubExprs[HI]); }
  bool isUnbounded() const { return !SubExprs[LO]; }
  Expr *getBody() const { return cast<Expr>(SubExprs[BODY]); }

  SourceLocation getForallLoc() const { return ForallLoc; }
  SourceLocation getLParenLoc() const { return LParenLoc; }
  SourceLocation getRParenLoc() const { return RParenLoc; }
  SourceLocation getBeginLoc() const LLVM_READONLY { return ForallLoc; }
  SourceLocation getEndLoc() const LLVM_READONLY { return RParenLoc; }

  static bool classof(const Stmt *T) {
    return T->getStmtClass() == ForallExprClass;
  }

  child_range children() {
    return child_range(&SubExprs[isUnbounded() ? BODY : LO],
                       &SubExprs[NUM_SUBEXPRS]);
  }
  const_child_range children() const {
    return const_child_range(&SubExprs[isUnbounded() ? BODY : LO],
                             &SubExprs[NUM_SUBEXPRS]);
  }
};

/// ExistsExpr - Represents an existential quantifier:
///   exists(binder, lo, hi, body)
/// means: there exists binder in [lo, hi) such that body holds;
/// exists(binder, body) ranges over all integers.
class ExistsExpr : public Expr {
  friend class ASTStmtReader;
  SourceLocation ExistsLoc;
  SourceLocation LParenLoc;
  SourceLocation RParenLoc;
  VarDecl *BoundVar;
  enum { LO, HI, BODY, NUM_SUBEXPRS };
  Stmt *SubExprs[NUM_SUBEXPRS];

public:
  ExistsExpr(SourceLocation ExistsLoc, SourceLocation LParenLoc,
             SourceLocation RParenLoc, VarDecl *BoundVar, Expr *Lo, Expr *Hi,
             Expr *Body, QualType BoolTy)
      : Expr(ExistsExprClass, BoolTy, VK_PRValue, OK_Ordinary),
        ExistsLoc(ExistsLoc), LParenLoc(LParenLoc), RParenLoc(RParenLoc),
        BoundVar(BoundVar) {
    SubExprs[LO] = Lo;
    SubExprs[HI] = Hi;
    SubExprs[BODY] = Body;
    setDependence(binderExprDependence(Lo, Hi, Body));
  }

  explicit ExistsExpr(EmptyShell Empty) : Expr(ExistsExprClass, Empty) {}

  VarDecl *getBoundVar() const { return BoundVar; }
  /// The bounds, or null when the binder ranges over all integers.
  Expr *getLo() const { return cast_or_null<Expr>(SubExprs[LO]); }
  Expr *getHi() const { return cast_or_null<Expr>(SubExprs[HI]); }
  bool isUnbounded() const { return !SubExprs[LO]; }
  Expr *getBody() const { return cast<Expr>(SubExprs[BODY]); }

  SourceLocation getExistsLoc() const { return ExistsLoc; }
  SourceLocation getLParenLoc() const { return LParenLoc; }
  SourceLocation getRParenLoc() const { return RParenLoc; }
  SourceLocation getBeginLoc() const LLVM_READONLY { return ExistsLoc; }
  SourceLocation getEndLoc() const LLVM_READONLY { return RParenLoc; }

  static bool classof(const Stmt *T) {
    return T->getStmtClass() == ExistsExprClass;
  }

  child_range children() {
    return child_range(&SubExprs[isUnbounded() ? BODY : LO],
                       &SubExprs[NUM_SUBEXPRS]);
  }
  const_child_range children() const {
    return const_child_range(&SubExprs[isUnbounded() ? BODY : LO],
                             &SubExprs[NUM_SUBEXPRS]);
  }
};

/// ContractChooseExpr - Represents choose(binder, body) or choose(binder, lo, hi,
/// body): an integer for which body holds (in [lo, hi)), when one exists, and
/// otherwise an unspecified integer; the same one for the same values of the
/// variables body mentions.
class ContractChooseExpr : public Expr {
  friend class ASTStmtReader;
  SourceLocation ChooseLoc;
  SourceLocation LParenLoc;
  SourceLocation RParenLoc;
  VarDecl *BoundVar;
  enum { LO, HI, BODY, NUM_SUBEXPRS };
  Stmt *SubExprs[NUM_SUBEXPRS];

public:
  ContractChooseExpr(SourceLocation ChooseLoc, SourceLocation LParenLoc,
             SourceLocation RParenLoc, VarDecl *BoundVar, Expr *Lo, Expr *Hi,
             Expr *Body, QualType Ty)
      : Expr(ContractChooseExprClass, Ty, VK_PRValue, OK_Ordinary),
        ChooseLoc(ChooseLoc), LParenLoc(LParenLoc), RParenLoc(RParenLoc),
        BoundVar(BoundVar) {
    SubExprs[LO] = Lo;
    SubExprs[HI] = Hi;
    SubExprs[BODY] = Body;
    setDependence(binderExprDependence(Lo, Hi, Body));
  }

  explicit ContractChooseExpr(EmptyShell Empty) : Expr(ContractChooseExprClass, Empty) {}

  VarDecl *getBoundVar() const { return BoundVar; }
  Expr *getLo() const { return cast_or_null<Expr>(SubExprs[LO]); }
  Expr *getHi() const { return cast_or_null<Expr>(SubExprs[HI]); }
  bool isUnbounded() const { return !SubExprs[LO]; }
  Expr *getBody() const { return cast<Expr>(SubExprs[BODY]); }
  /// cppverify::set_of(k, [lo, hi,] body): the set of the integers for which
  /// body holds (in [lo, hi)), of type cppverify::set.
  bool isSetComprehension() const { return getType()->isRecordType(); }

  SourceLocation getChooseLoc() const { return ChooseLoc; }
  SourceLocation getLParenLoc() const { return LParenLoc; }
  SourceLocation getRParenLoc() const { return RParenLoc; }
  SourceLocation getBeginLoc() const LLVM_READONLY { return ChooseLoc; }
  SourceLocation getEndLoc() const LLVM_READONLY { return RParenLoc; }

  static bool classof(const Stmt *T) {
    return T->getStmtClass() == ContractChooseExprClass;
  }

  child_range children() {
    return child_range(&SubExprs[isUnbounded() ? BODY : LO],
                       &SubExprs[NUM_SUBEXPRS]);
  }
  const_child_range children() const {
    return const_child_range(&SubExprs[isUnbounded() ? BODY : LO],
                             &SubExprs[NUM_SUBEXPRS]);
  }
};

/// OldExpr - Represents old(expr), referring to the value of expr at
/// function entry. Only valid in postconditions and proof function bodies.
class OldExpr : public Expr {
  friend class ASTStmtReader;
  SourceLocation OldLoc;
  SourceLocation LParenLoc;
  SourceLocation RParenLoc;
  Stmt *Inner;

public:
  OldExpr(SourceLocation OldLoc, SourceLocation LParenLoc,
          SourceLocation RParenLoc, Expr *Inner)
      : Expr(OldExprClass, Inner->getType(), VK_PRValue, OK_Ordinary),
        OldLoc(OldLoc), LParenLoc(LParenLoc), RParenLoc(RParenLoc),
        Inner(Inner) {
    setDependence(Inner->getDependence());
  }

  explicit OldExpr(EmptyShell Empty) : Expr(OldExprClass, Empty) {}

  Expr *getInner() const { return cast<Expr>(Inner); }

  SourceLocation getOldLoc() const { return OldLoc; }
  SourceLocation getLParenLoc() const { return LParenLoc; }
  SourceLocation getRParenLoc() const { return RParenLoc; }
  SourceLocation getBeginLoc() const LLVM_READONLY { return OldLoc; }
  SourceLocation getEndLoc() const LLVM_READONLY { return RParenLoc; }

  static bool classof(const Stmt *T) {
    return T->getStmtClass() == OldExprClass;
  }

  child_range children() { return child_range(&Inner, &Inner + 1); }
  const_child_range children() const {
    return const_child_range(&Inner, &Inner + 1);
  }
};

/// ResultExpr - Represents cppverify::result in postconditions, referring to
/// the return value of the enclosing function.
class ResultExpr : public Expr {
  friend class ASTStmtReader;
  SourceLocation ResultLoc;
  SourceLocation EndLoc;

public:
  ResultExpr(SourceLocation ResultLoc, SourceLocation EndLoc,
             QualType ReturnType)
      : Expr(ResultExprClass, ReturnType, VK_PRValue, OK_Ordinary),
        ResultLoc(ResultLoc), EndLoc(EndLoc) {
    // In a template, the return type may depend on its parameters.
    setDependence(
        toExprDependenceForImpliedType(ReturnType->getDependence()));
  }

  explicit ResultExpr(EmptyShell Empty) : Expr(ResultExprClass, Empty) {}

  SourceLocation getResultLoc() const { return ResultLoc; }
  SourceLocation getBeginLoc() const LLVM_READONLY { return ResultLoc; }
  SourceLocation getEndLoc() const LLVM_READONLY { return EndLoc; }

  static bool classof(const Stmt *T) {
    return T->getStmtClass() == ResultExprClass;
  }

  child_range children() {
    return child_range(child_iterator(), child_iterator());
  }
  const_child_range children() const {
    return const_child_range(const_child_iterator(), const_child_iterator());
  }
};

} // namespace clang

#endif // LLVM_CLANG_AST_EXPRCONTRACT_H
