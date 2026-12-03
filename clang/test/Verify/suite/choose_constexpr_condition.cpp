// RUN: not %cpp-verify --jobs=1 --timeout=3000 %s -- -std=c++17 2>&1 | FileCheck %s

// The condition of a choose is evaluated at every candidate, as the body of
// a quantifier is. Where it calls a constexpr function, that call's C++
// definedness is checked for every candidate in the range.

typedef unsigned long long u64;
constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }
constexpr int per(int d) { return 100 / d; }

cppverify::proof void nonzero_has_bit(u64 a)
  cppverify::pre(a != 0)
  cppverify::post(cppverify::exists(c, 0, 64, test_bit(a, c)))
{
}
// CHECK: Verified: nonzero_has_bit

// A witness the lemma gives: the chosen position is in range and set.
int pick(u64 a)
  cppverify::pre(a != 0)
{
  cppverify::ghost { nonzero_has_bit(a); }
  cppverify::ghost int c = cppverify::choose(c0, 0, 64, test_bit(a, c0));
  cppverify::check(0 <= c && c < 64 && test_bit(a, c));
  return 0;
}
// CHECK: Verified: pick

// Memory read in the condition.
int pick_at(const u64 *w)
  cppverify::pre(cppverify::valid(w, 1) && w[0] != 0)
{
  cppverify::ghost { nonzero_has_bit(w[0]); }
  cppverify::ghost int c = cppverify::choose(c0, 0, 64, test_bit(w[0], c0));
  cppverify::check(test_bit(w[0], c));
  return 0;
}
// CHECK: Verified: pick_at

// 100 / d is undefined at the candidate 0: the check is made, and it is not
// proved. (The solver does not find the candidate within the time.)
int divides(int x)
{
  cppverify::ghost int c = cppverify::choose(d, 0, 5, per(d) == 50);
  return x;
}
// CHECK: Unresolved: divides [backend=z3] [reason=solver.timeout] ({{.*}}::division-by-zero@
