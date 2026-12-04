// RUN: %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s

// A bitset over a buffer of 64-bit words, specified bit by bit: the case
// study of the website (case-studies/bitset.rst), after the bitset of
// https://willcrichton.net/notes/verus-lean-bitset/.

// CHECK: Verified: set_bit_test
// CHECK: Verified: test_bit_or
// CHECK: Verified: subset_bits
// CHECK: Verified: subset_witness
// CHECK: Verified: zero_bits
// CHECK: Verified: contains
// CHECK: Verified: insert
// CHECK: Verified: clear
// CHECK: Verified: unite
// CHECK: Verified: is_subset
// CHECK: Verified: client
// CHECK: Summary: 11 verified

typedef unsigned long long u64;

constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }
constexpr u64 set_bit(u64 w, int b) { return w | (1ULL << b); }
constexpr int num_words(int d) { return d / 64 + (d % 64 != 0 ? 1 : 0); }

cppverify::proof void set_bit_test(u64 x, int b, int c)
  cppverify::pre(0 <= b && b < 64 && 0 <= c && c < 64)
  cppverify::post(test_bit(set_bit(x, b), c) == (c == b || test_bit(x, c)))
{
}

cppverify::proof void test_bit_or(u64 a, u64 b, int c)
  cppverify::pre(0 <= c && c < 64)
  cppverify::post(test_bit(a | b, c) == (test_bit(a, c) || test_bit(b, c)))
{
}

cppverify::proof void subset_bits(u64 a, u64 b, int c)
  cppverify::pre((a & ~b) == 0 && 0 <= c && c < 64)
  cppverify::post(!test_bit(a, c) || test_bit(b, c))
{
}

cppverify::proof void subset_witness(u64 a, u64 b)
  cppverify::pre((a & ~b) != 0)
  cppverify::post(cppverify::exists(c, 0, 64, test_bit(a, c) && !test_bit(b, c)))
{
}

cppverify::proof void zero_bits(int c)
  cppverify::pre(0 <= c && c < 64)
  cppverify::post(!test_bit(0, c))
{
}

bool contains(const u64 *w, int d, int n)
  cppverify::pre(cppverify::valid(w, num_words(d)) && 0 <= n && n < d)
  cppverify::post(cppverify::result == test_bit(w[n / 64], n % 64))
{
  return ((w[n / 64] >> (n % 64)) & 1ULL) != 0;
}

void insert(u64 *w, int d, int n)
  cppverify::pre(cppverify::valid(w, num_words(d)) && 0 <= n && n < d)
  cppverify::modifies(w[n / 64])
  cppverify::post(cppverify::forall(k, 0, 64 * num_words(d),
      test_bit(w[k / 64], k % 64) == (k == n || cppverify::old(test_bit(w[k / 64], k % 64)))))
{
  w[n / 64] = set_bit(w[n / 64], n % 64);
  cppverify::check(cppverify::forall(k, 0, 64 * num_words(d),
      test_bit(w[k / 64], k % 64) == (k == n || cppverify::old(test_bit(w[k / 64], k % 64))))) by {
    set_bit_test(cppverify::old(w[n / 64]), n % 64, k % 64);
  }
}

void clear(u64 *w, int d)
  cppverify::pre(cppverify::valid(w, num_words(d)) && 0 <= d)
  cppverify::modifies(w[0 : num_words(d)])
  cppverify::post(cppverify::forall(k, 0, 64 * num_words(d), !test_bit(w[k / 64], k % 64)))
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
  cppverify::check(cppverify::forall(k, 0, 64 * nw, !test_bit(w[k / 64], k % 64))) by {
    zero_bits(k % 64);
  }
}

void unite(u64 *s, const u64 *t, int d)
  cppverify::pre(cppverify::valid(s, num_words(d)) && cppverify::valid(t, num_words(d)) && 0 <= d)
  cppverify::modifies(s[0 : num_words(d)])
  cppverify::post(cppverify::forall(k, 0, 64 * num_words(d),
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
  cppverify::check(cppverify::forall(k, 0, 64 * nw,
      test_bit(s[k / 64], k % 64) ==
        (cppverify::old(test_bit(s[k / 64], k % 64)) || test_bit(t[k / 64], k % 64)))) by {
    test_bit_or(cppverify::old(s[k / 64]), t[k / 64], k % 64);
  }
}

bool is_subset(const u64 *s, const u64 *t, int d)
  cppverify::pre(cppverify::valid(s, num_words(d)) && cppverify::valid(t, num_words(d)) && 0 <= d)
  cppverify::pre(cppverify::forall(k, 0, 64 * num_words(d), k < d || !test_bit(s[k / 64], k % 64)))
  cppverify::post(cppverify::result == cppverify::forall(k, 0, d,
      !test_bit(s[k / 64], k % 64) || test_bit(t[k / 64], k % 64)))
{
  int nw = num_words(d);
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, (s[j] & ~t[j]) == 0))
    cppverify::decreases(nw - i)
  {
    if ((s[i] & ~t[i]) != 0) {
      cppverify::ghost { subset_witness(s[i], t[i]); }
      cppverify::ghost int wc = cppverify::choose(c0, 0, 64, test_bit(s[i], c0) && !test_bit(t[i], c0));
      cppverify::ghost int wk = 64 * i + wc;
      cppverify::check(wk / 64 == i && wk % 64 == wc);
      cppverify::check(test_bit(s[wk / 64], wk % 64) && !test_bit(t[wk / 64], wk % 64));
      cppverify::check(wk < d);
      return false;
    }
  }
  cppverify::check(cppverify::forall(k, 0, d,
      !test_bit(s[k / 64], k % 64) || test_bit(t[k / 64], k % 64))) by {
    subset_bits(s[k / 64], t[k / 64], k % 64);
  }
  return true;
}

// The operations compose: each says what it does to every bit of the
// buffer, so the unused bits stay clear for is_subset.
bool client(u64 *a, u64 *b, int d)
  cppverify::pre(cppverify::valid(a, num_words(d)) && cppverify::valid(b, num_words(d)) && 100 <= d)
  cppverify::modifies(a[0 : num_words(d)], b[0 : num_words(d)])
  cppverify::post(cppverify::result)
{
  clear(a, d);
  clear(b, d);
  insert(b, d, 70);
  return is_subset(a, b, d);
}
