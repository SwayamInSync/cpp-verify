// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s
// RUN: rm -rf %t && %cpp-verify --jobs=1 --function=clear --dump-smt2=%t %s -- -std=c++17 > /dev/null 2>&1
// RUN: grep -h "div __quant" -r %t | FileCheck %s --check-prefix=NATURAL
// RUN: rm -rf %t.marked && %cpp-verify --jobs=1 --function=clear_marked --dump-smt2=%t.marked %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=MARKED
// RUN: grep -h -A4 ":pattern" -r %t.marked | FileCheck %s --check-prefix=PATTERN
// RUN: %if cvc5 %{ rm -rf %t.cvc5 && %cpp-verify --jobs=1 --backend=cvc5 --function=truncates --dump-smt2=%t.cvc5 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=CVC5 %}
// RUN: %if cvc5 %{ grep -h "(div q" -r %t.cvc5 | FileCheck %s --check-prefix=CVC5-NATURAL %}

// A quantifier's variable has the range the quantifier gives it. From a
// non-negative start, its quotient and remainder by a positive constant are
// the solver's own div and mod, and its conversion to a type that holds the
// range is the variable. Both keep a case split out of the terms a trigger
// has to name, so a fact stated for bit k of word k / 64 is found again for
// the same k. A range that may be negative keeps C++'s truncating division.

// NATURAL: (div __quant
// CVC5: Verified: truncates
// CVC5-NATURAL: (div q
// MARKED: Verified: clear_marked
// PATTERN: (div __quant

typedef unsigned long long u64;

constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }
constexpr u64 set_bit(u64 w, int b) { return w | (1ULL << b); }
constexpr int num_words(int d) { return d / 64 + (d % 64 != 0 ? 1 : 0); }

cppverify::proof void set_bit_test(u64 x, int b, int c)
  cppverify::pre(0 <= b && b < 64 && 0 <= c && c < 64)
  cppverify::post(test_bit(set_bit(x, b), c) == (c == b || test_bit(x, c)))
{
}
// CHECK: Verified: set_bit_test

cppverify::proof void test_bit_or(u64 a, u64 b, int c)
  cppverify::pre(0 <= c && c < 64)
  cppverify::post(test_bit(a | b, c) == (test_bit(a, c) || test_bit(b, c)))
{
}
// CHECK: Verified: test_bit_or

cppverify::proof void zero_bits(int c)
  cppverify::pre(0 <= c && c < 64)
  cppverify::post(!test_bit(0, c))
{
}
// CHECK: Verified: zero_bits

void insert(u64 *w, int d, int n)
  cppverify::pre(cppverify::valid(w, num_words(d)) && 0 <= n && n < d)
  cppverify::modifies(w[n / 64])
  cppverify::post(cppverify::forall(k, 0, d,
      test_bit(w[k / 64], k % 64) == (k == n || cppverify::old(test_bit(w[k / 64], k % 64)))))
{
  w[n / 64] = set_bit(w[n / 64], n % 64);
  cppverify::check(cppverify::forall(k, 0, d,
      test_bit(w[k / 64], k % 64) == (k == n || cppverify::old(test_bit(w[k / 64], k % 64))))) by {
    set_bit_test(cppverify::old(w[n / 64]), n % 64, k % 64);
  }
}
// CHECK: Verified: insert

void clear(u64 *w, int d)
  cppverify::pre(cppverify::valid(w, num_words(d)) && 0 <= d)
  cppverify::modifies(w[0 : num_words(d)])
  cppverify::post(cppverify::forall(k, 0, d, !test_bit(w[k / 64], k % 64)))
{
  int nw = num_words(d);
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, w[j] == 0))
    cppverify::modifies(w[0 : nw])
    cppverify::decreases(nw - i)
  {
    w[i] = 0;
  }
  cppverify::check(cppverify::forall(k, 0, d, !test_bit(w[k / 64], k % 64))) by {
    zero_bits(k % 64);
  }
}
// CHECK: Verified: clear

void unite(u64 *s, const u64 *t, int d)
  cppverify::pre(cppverify::valid(s, num_words(d)) && cppverify::valid(t, num_words(d)) && 0 <= d)
  cppverify::modifies(s[0 : num_words(d)])
  cppverify::post(cppverify::forall(k, 0, d,
      test_bit(s[k / 64], k % 64) ==
        (cppverify::old(test_bit(s[k / 64], k % 64)) || test_bit(t[k / 64], k % 64))))
{
  int nw = num_words(d);
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, s[j] == (cppverify::old(s[j]) | t[j])))
    cppverify::invariant(cppverify::forall(j, i, nw, s[j] == cppverify::old(s[j])))
    cppverify::modifies(s[0 : nw])
    cppverify::decreases(nw - i)
  {
    s[i] = s[i] | t[i];
  }
  cppverify::check(cppverify::forall(k, 0, d,
      test_bit(s[k / 64], k % 64) ==
        (cppverify::old(test_bit(s[k / 64], k % 64)) || test_bit(t[k / 64], k % 64)))) by {
    test_bit_or(cppverify::old(s[k / 64]), t[k / 64], k % 64);
  }
}
// CHECK: Verified: unite

// C++ division truncates toward zero and the remainder has the dividend's
// sign: -3 / 2 is -1 and -3 % 2 is -1, where the solver's are -2 and 1.
int truncates(int x)
  cppverify::post(cppverify::forall(k, -3, 0, k / 2 >= -1 && k % 2 <= 0))
  cppverify::post(cppverify::exists(k, -3, 3, k % 2 == -1 && k / 2 == -1))
  cppverify::post(cppverify::forall(k, 0, 7, k / 2 * 2 + k % 2 == k && k % 2 >= 0))
{
  return x;
}
// CHECK: Verified: truncates

// The same from a start below zero with an end the solver does not know,
// which keeps the quantifier a quantifier.
int truncates_open(int n)
  cppverify::pre(-2 <= n && n <= 0)
  cppverify::post(cppverify::forall(k, -3, n, k / 2 >= -1 && k % 2 <= 0 && k / 2 * 2 + k % 2 == k))
{
  return n;
}
// CHECK: Verified: truncates_open

int floors_open(int n)
  cppverify::pre(-2 <= n && n <= 0)
  cppverify::post(cppverify::forall(k, -3, n, k / 2 == -2 || k / 2 == -1))
{
  return n;
}
// CHECK: error: verification failed: floors_open [postcondition]

// From zero the two agree, and what is false of one is false of the other.
int natural_wrong(int n)
  cppverify::pre(2 <= n && n <= 100)
  cppverify::post(cppverify::forall(k, 0, n, k / 2 == k))
{
  return n;
}
// CHECK: error: verification failed: natural_wrong [postcondition]

int natural_remainder_wrong(int n)
  cppverify::pre(2 <= n && n <= 100)
  cppverify::post(cppverify::exists(k, 0, n, k % 2 == -1))
{
  return n;
}
// CHECK: error: verification failed: natural_remainder_wrong [postcondition]

// A trigger the contract names is written as the body is.
void clear_marked(u64 *w, int d)
  cppverify::pre(cppverify::valid(w, num_words(d)) && 0 <= d)
  cppverify::modifies(w[0 : num_words(d)])
  cppverify::post(cppverify::forall(k, 0, d, !test_bit(cppverify::trigger(w[k / 64]), k % 64)))
{
  int nw = num_words(d);
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, w[j] == 0))
    cppverify::modifies(w[0 : nw])
    cppverify::decreases(nw - i)
  {
    w[i] = 0;
  }
  cppverify::check(cppverify::forall(k, 0, d, !test_bit(cppverify::trigger(w[k / 64]), k % 64))) by {
    zero_bits(k % 64);
  }
}
// CHECK: Verified: clear_marked
