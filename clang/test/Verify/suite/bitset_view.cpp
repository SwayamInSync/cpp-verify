// RUN: %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s

// The bitset of bitset.cpp, specified by the set of integers its buffer
// stands for: each operation says what it does to that set.

// CHECK: Verified: set_bit_test
// CHECK: Verified: test_bit_or
// CHECK: Verified: contains
// CHECK: Verified: insert
// CHECK: Verified: unite
// CHECK: Verified: subset_bits
// CHECK: Verified: subset_witness
// CHECK: Verified: missing_bit
// CHECK: Verified: zero_bits
// CHECK: Verified: clear
// CHECK: Verified: is_subset
// CHECK: Verified: client
// CHECK: Summary: 12 verified

using cppverify::set;
typedef unsigned long long u64;

constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }
constexpr u64 set_bit(u64 w, int b) { return w | (1ULL << b); }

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

// The set a buffer of nw words stands for.
cppverify::spec set view(const u64 *w, int nw) {
  return cppverify::set_of(k, 0, 64 * nw, test_bit(w[k / 64], k % 64));
}

bool contains(const u64 *w, int nw, int n)
  cppverify::pre(cppverify::valid(w, nw) && 0 <= n && n < 64 * nw)
  cppverify::post(cppverify::result == view(w, nw).contains(n))
{
  return ((w[n / 64] >> (n % 64)) & 1ULL) != 0;
}

void insert(u64 *w, int nw, int n)
  cppverify::pre(cppverify::valid(w, nw) && 0 <= n && n < 64 * nw)
  cppverify::modifies(w[n / 64])
  cppverify::post(view(w, nw) == cppverify::old(view(w, nw)).insert(n))
{
  u64 before = w[n / 64];
  cppverify::check(cppverify::forall(c, 0, 64,
      test_bit(set_bit(before, n % 64), c) == (c == n % 64 || test_bit(before, c)))) by {
    set_bit_test(before, n % 64, c);
  }
  w[n / 64] = set_bit(before, n % 64);
}

void unite(u64 *s, const u64 *t, int nw)
  cppverify::pre(cppverify::valid(s, nw) && cppverify::valid(t, nw) && 0 <= nw)
  cppverify::modifies(s[0 : nw])
  cppverify::post(view(s, nw) == cppverify::old(view(s, nw)).unite(view(t, nw)))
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
  cppverify::check(cppverify::forall(k, 0, 64 * nw,
      test_bit(s[k / 64], k % 64) ==
        (cppverify::old(test_bit(s[k / 64], k % 64)) || test_bit(t[k / 64], k % 64)))) by {
    test_bit_or(cppverify::old(s[k / 64]), t[k / 64], k % 64);
  }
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

// A bit of a that b lacks, named.
cppverify::proof int missing_bit(u64 a, u64 b)
  cppverify::pre((a & ~b) != 0)
  cppverify::post(0 <= cppverify::result && cppverify::result < 64)
  cppverify::post(test_bit(a, cppverify::result) && !test_bit(b, cppverify::result))
{
  subset_witness(a, b);
  int c = cppverify::choose(c0, 0, 64, test_bit(a, c0) && !test_bit(b, c0));
  return c;
}

cppverify::proof void zero_bits(int c)
  cppverify::pre(0 <= c && c < 64)
  cppverify::post(!test_bit(0, c))
{
}

void clear(u64 *w, int nw)
  cppverify::pre(cppverify::valid(w, nw) && 0 <= nw)
  cppverify::modifies(w[0 : nw])
  cppverify::post(view(w, nw) == cppverify::set_empty())
{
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

bool is_subset(const u64 *s, const u64 *t, int nw)
  cppverify::pre(cppverify::valid(s, nw) && cppverify::valid(t, nw) && 0 <= nw)
  cppverify::post(cppverify::result == view(s, nw).subset_of(view(t, nw)))
{
  for (int i = 0; i < nw; i = i + 1)
    cppverify::invariant(0 <= i && i <= nw)
    cppverify::invariant(cppverify::forall(j, 0, i, (s[j] & ~t[j]) == 0))
    cppverify::decreases(nw - i)
  {
    if ((s[i] & ~t[i]) != 0) {
      cppverify::ghost int wc = missing_bit(s[i], t[i]);
      cppverify::ghost long long wk = 64LL * i + wc;
      cppverify::check(wk / 64 == i && wk % 64 == wc);
      cppverify::check(view(s, nw).contains(wk) && !view(t, nw).contains(wk));
      return false;
    }
  }
  cppverify::check(cppverify::forall(k, 0, 64 * nw,
      !test_bit(s[k / 64], k % 64) || test_bit(t[k / 64], k % 64))) by {
    subset_bits(s[k / 64], t[k / 64], k % 64);
  }
  return true;
}

// The operations compose through the sets they stand for.
bool client(u64 *a, u64 *b, int nw)
  cppverify::pre(cppverify::valid(a, nw) && cppverify::valid(b, nw) && 0 < nw)
  cppverify::modifies(a[0 : nw], b[0 : nw])
  cppverify::post(cppverify::result)
{
  clear(a, nw);
  clear(b, nw);
  insert(b, nw, 5);
  unite(a, b, nw);
  cppverify::check(view(a, nw).contains(5));
  return is_subset(b, a, nw) && contains(a, nw, 5);
}
