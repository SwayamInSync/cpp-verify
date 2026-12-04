// RUN: %clang -std=c++17 -fverify-contracts -fsyntax-only %s
// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s
// RUN: %cpp-verify --jobs=1 --int-encoding=integer %s -- -std=c++17 -DWORDS_ONLY 2>&1 | FileCheck %s --check-prefix=INTEGER
// RUN: rm -rf %t && not %cpp-verify --jobs=1 --dump-smt2=%t %s -- -std=c++17 > /dev/null 2>&1
// RUN: grep -l "declare-fun cppverify.or_u64 (Int Int) Int" -r %t | FileCheck %s --check-prefix=SCRIPT
// RUN: %if cvc5 %{ %cpp-verify --jobs=1 --backend=cvc5 %s -- -std=c++17 -DWORDS_ONLY -DNO_LOOPS 2>&1 | FileCheck %s --check-prefix=CVC5 %}
// RUN: rm -rf %t.bv && not %cpp-verify --jobs=1 --int-encoding=bitvector --function=wrong_or --dump-smt2=%t.bv %s -- -std=c++17 > /dev/null 2>&1
// RUN: ls %t.bv | FileCheck %s --check-prefix=EXACT
// RUN: not grep -l "declare-fun cppverify.or_u64" -r %t.bv

// A query with a bit-level operation on a non-constant operand is first tried
// with the operation as an uninterpreted integer function. That proves what
// follows from equal operands giving equal results, which is what a loop over
// the words of a buffer needs, without the bit-vector theory. Whatever the
// attempt does not prove is decided by the exact encodings, so a wrong claim
// about the bits still fails with a counterexample.

// SCRIPT: unite
// EXACT: wrong_or

// CVC5: Verified: contains
// CVC5: Verified: masked

// INTEGER: Verified: contains
// INTEGER: Verified: unite
// INTEGER: Verified: is_subset
// INTEGER: Verified: masked

typedef unsigned long long u64;

constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }
constexpr u64 set_bit(u64 w, int b) { return w | (1ULL << b); }

bool contains(const u64 *w, int nw, int n)
  cppverify::pre(cppverify::valid(w, nw) && 0 <= n && n / 64 < nw)
  cppverify::post(cppverify::result == test_bit(w[n / 64], n % 64))
{
  return ((w[n / 64] >> (n % 64)) & 1ULL) != 0;
}
// CHECK: Verified: contains

#ifndef NO_LOOPS
void unite(u64 *s, const u64 *t, int nw)
  cppverify::pre(cppverify::valid(s, nw) && cppverify::valid(t, nw) && 0 <= nw)
  cppverify::modifies(s[0 : nw])
  cppverify::post(cppverify::forall(j, 0, nw, s[j] == (cppverify::old(s[j]) | t[j])))
{
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, s[j] == (cppverify::old(s[j]) | t[j])))
    cppverify::invariant(cppverify::forall(j, i, nw, s[j] == cppverify::old(s[j])))
    cppverify::modifies(s[0 : nw])
    cppverify::decreases(nw - i)
  {
    s[i] = s[i] | t[i];
  }
}
// CHECK: Verified: unite

bool is_subset(const u64 *s, const u64 *t, int nw)
  cppverify::pre(cppverify::valid(s, nw) && cppverify::valid(t, nw) && 0 <= nw)
  cppverify::post(cppverify::result == cppverify::forall(j, 0, nw, (s[j] & ~t[j]) == 0))
{
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, (s[j] & ~t[j]) == 0))
    cppverify::decreases(nw - i)
  {
    if ((s[i] & ~t[i]) != 0)
      return false;
  }
  return true;
}
// CHECK: Verified: is_subset
#endif

#ifndef WORDS_ONLY
// A fact about bits is a lemma, proved on bit-vectors by itself; where it is
// used, both sides name the same operations.
cppverify::proof void set_bit_test(u64 x, int b, int c)
  cppverify::pre(0 <= b && b < 64 && 0 <= c && c < 64)
  cppverify::post(test_bit(set_bit(x, b), c) == (c == b || test_bit(x, c)))
{
}
// CHECK: Verified: set_bit_test

void insert(u64 *w, int d, int n)
  cppverify::pre(cppverify::valid(w, d / 64 + 1) && 0 <= n && n < d)
  cppverify::modifies(w[n / 64])
  cppverify::post(cppverify::forall(k, 0, d,
      test_bit(w[k / 64], k % 64) == (k == n || cppverify::old(test_bit(w[k / 64], k % 64)))))
{
  u64 before = w[n / 64];
  cppverify::check(cppverify::forall(c, 0, 64,
      test_bit(set_bit(before, n % 64), c) == (c == n % 64 || test_bit(before, c)))) by {
    set_bit_test(before, n % 64, c);
  }
  w[n / 64] = set_bit(before, n % 64);
}
// CHECK: Verified: insert
#endif

// The facts stated of the functions: a result is a value of its type, and of
// unsigned operands a conjunction is at most each, a disjunction at least
// each, and a right shift at most the shifted value.
int masked(const int *t, unsigned i, unsigned m)
  cppverify::pre(cppverify::valid(t, 16) && m < 16)
{
  return t[i & m];
}
// CHECK: Verified: masked

#ifndef WORDS_ONLY
unsigned bounds(unsigned a, unsigned b, unsigned k)
  cppverify::pre(k < 32)
  cppverify::post((b & a) <= a && (a | b) >= b && (a >> k) <= a)
  cppverify::post((a ^ b) == (b ^ a))
{
  return a;
}
// CHECK: Verified: bounds

// True, but not by those facts: the attempt finds a model, which is not a
// counterexample, and the exact encoding proves the claim.
unsigned xor_equal(unsigned a, unsigned b)
  cppverify::pre(a == b)
  cppverify::post((a ^ b) == 0 && (a & ~b) == 0)
{
  return a;
}
// CHECK: Verified: xor_equal

// None of these follows from those facts, and none is true.
u64 wrong_or(const u64 *p, u64 b)
  cppverify::pre(cppverify::valid(p, 1))
  cppverify::post(cppverify::result == (p[0] & b))
{
  return p[0] | b;
}
// CHECK: error: verification failed: wrong_or [postcondition] [backend=z3] [reason=counterexample]
// CHECK: note: counterexample: p = {{.*}}, b = {{.*}}, result =

unsigned xor_bound(unsigned a, unsigned b)
  cppverify::post((a ^ b) <= a)
{
  return a;
}
// CHECK: error: verification failed: xor_bound [postcondition] [backend=z3] [reason=counterexample]

unsigned shl_bound(unsigned a, unsigned b)
  cppverify::pre(b < 32)
  cppverify::post((a << b) >= a)
{
  return a;
}
// CHECK: error: verification failed: shl_bound [postcondition] [backend=z3] [reason=counterexample]

unsigned xor_self(unsigned a)
  cppverify::post((a ^ a) == 1 || (a | a) != a || (a & 0) != 0 || (a | 0) != a)
{
  return a;
}
// CHECK: error: verification failed: xor_self [postcondition] [backend=z3] [reason=counterexample]

unsigned shl_upper_bound(unsigned a, unsigned b)
  cppverify::pre(b < 32)
  cppverify::post((a << b) <= a)
{
  return a;
}
// CHECK: error: verification failed: shl_upper_bound [postcondition] [backend=z3] [reason=counterexample]

int signed_and_bound(int a, int b)
  cppverify::post((a & b) <= a)
{
  return a;
}
// CHECK: error: verification failed: signed_and_bound [postcondition] [backend=z3] [reason=counterexample]

unsigned or_upper_bound(unsigned a, unsigned b)
  cppverify::post((a | b) <= a)
{
  return a;
}
// CHECK: error: verification failed: or_upper_bound [postcondition] [backend=z3] [reason=counterexample]
#endif
