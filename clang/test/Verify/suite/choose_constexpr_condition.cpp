// RUN: not %cpp-verify --jobs=1 --timeout=3000 %s -- -std=c++17 2>&1 | FileCheck %s

// The condition of a choose is evaluated at every candidate, as the body of
// a quantifier is. Where it calls a constexpr function, that call's C++
// definedness is checked for every candidate in the range.

typedef unsigned long long u64;
constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }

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

// The candidate 64 is one too many for the shift, whether the condition
// calls a function or has the shift itself: the check is made and is not
// proved. (Whether the solver finds the candidate or runs out of time is its
// own business.)
int past_the_end(u64 a)
  cppverify::pre(a != 0)
{
  cppverify::ghost int c = cppverify::choose(c0, 0, 65, test_bit(a, c0));
  return 0;
}
// CHECK: {{Unresolved: past_the_end|verification failed: past_the_end}}{{.*}}shift

int past_the_end_inline(u64 a)
  cppverify::pre(a != 0)
{
  cppverify::ghost int c = cppverify::choose(c0, 0, 65, ((a >> c0) & 1ULL) != 0);
  return 0;
}
// CHECK: {{Unresolved: past_the_end_inline|verification failed: past_the_end_inline}}{{.*}}shift

// Within the range, the shift written in the condition is defined.
int pick_inline(u64 a)
  cppverify::pre(a != 0)
{
  cppverify::ghost { nonzero_has_bit(a); }
  cppverify::ghost int c = cppverify::choose(c0, 0, 64, ((a >> c0) & 1ULL) != 0);
  cppverify::check(0 <= c && c < 64 && ((a >> c) & 1ULL) != 0);
  return 0;
}
// CHECK: Verified: pick_inline

// One choice shared by two places, each with its own word.
int pick_two(u64 a, u64 b)
  cppverify::pre(a != 0 && b != 0)
{
  cppverify::ghost { nonzero_has_bit(a); nonzero_has_bit(b); }
  cppverify::ghost int ca = cppverify::choose(c0, 0, 64, test_bit(a, c0));
  cppverify::ghost int cb = cppverify::choose(c0, 0, 64, test_bit(b, c0));
  cppverify::check(test_bit(a, ca) && test_bit(b, cb));
  return 0;
}
// CHECK: Verified: pick_two
