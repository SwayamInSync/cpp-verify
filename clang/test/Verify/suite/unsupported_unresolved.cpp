// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=REACHED
// RUN: not %cpp-verify --jobs=1 --solver-rlimit=1 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=GAVE-UP

// A construct the verifier cannot model fails closed unless the solver shows
// that it is never reached. A solver that gives up on that question leaves
// the construct in the way, and the result names it all the same.

typedef unsigned long long u64;
constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }

int pick(u64 a)
  cppverify::pre(a != 0)
{
  cppverify::ghost int c = cppverify::choose(c0, 0, 64, test_bit(a, c0));
  return 0;
}
// REACHED: Unresolved: pick [backend=z3] [reason=construct.unsupported] (the verifier cannot model a construct here: the call of
// GAVE-UP: Unresolved: pick [backend=z3] [reason=construct.unsupported] (the verifier cannot model a construct here, and did not show that it is never reached: the call of

// Never reached, which the solver shows within any limit that lets it start.
int never(u64 a)
  cppverify::pre(a != 0)
{
  if (a == 0) {
    cppverify::ghost int c = cppverify::choose(c0, 0, 64, test_bit(a, c0));
  }
  return 0;
}
// REACHED: Verified: never
