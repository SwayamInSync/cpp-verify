// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=REACHED
// RUN: not %cpp-verify --jobs=1 --solver-rlimit=1 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=GAVE-UP
// RUN: %if cvc5 %{ not %cpp-verify --jobs=1 --backend=race --solver-rlimit=1 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=ONCE %}

// A construct the verifier cannot model fails closed unless the solver shows
// that it is never reached. A solver that gives up on that question keeps
// its reason, which a larger limit may change, and the result names the
// construct all the same.

static void helper(int *p) {
  *p = *p + 1;
  cppverify::check(*p == cppverify::old(*p) + 1);
}

void reached(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100)
  cppverify::modifies(*p)
{
  helper(p);
}
// REACHED: Unresolved: reached [backend=z3] [reason=construct.unsupported] (the verifier cannot model a construct here: helper has no contract and uses cppverify::old
// GAVE-UP: Unresolved: reached [backend=z3] [reason=solver.resource-limit] ({{.*}}max. resource limit exceeded; helper has no contract and uses cppverify::old

// Never reached, which the solver shows where its limit lets it.
void never(int *p, int n)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100 && n > 0)
  cppverify::modifies(*p)
{
  if (n < 0)
    helper(p);
}
// REACHED: Verified: never

// The note once, also from a backend that passes on another's result.
// ONCE: Unresolved: reached
// ONCE-SAME: helper has no contract and uses cppverify::old
// ONCE-NOT: give it a contract; helper has no contract
// GAVE-UP: Unresolved: never [backend=z3] [reason=solver.resource-limit] ({{.*}}; helper has no contract and uses cppverify::old
