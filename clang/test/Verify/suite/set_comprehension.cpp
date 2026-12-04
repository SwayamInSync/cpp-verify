// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s
// RUN: %if cvc5 %{ not %cpp-verify --jobs=1 --backend=cvc5 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=CVC5 %}

// cppverify::set_of(k, body) is the set of the integers for which body
// holds, and cppverify::set_of(k, lo, hi, body) of those in [lo, hi): a
// function of the values the body mentions, known by its members,
// forall k. set.contains(k) == body.

// CVC5: Verified: members
// CVC5: Verified: algebra
// CVC5: Verified: clear_one
// CVC5: Verified: read_only

using cppverify::set;

cppverify::spec set evens() { return cppverify::set_of(k, k % 2 == 0); }
cppverify::spec set below(int n) { return cppverify::set_of(k, 0, n, true); }

cppverify::proof void members()
  cppverify::post(evens().contains(4) && !evens().contains(3))
  cppverify::post(below(3).contains(2) && !below(3).contains(3) && !below(3).contains(-1))
{
}
// CHECK: Verified: members

cppverify::proof void wrong_finite()
  cppverify::post(below(3).contains(5))
{
}
// CHECK: error: verification failed: wrong_finite [postcondition] [backend=z3] [reason=counterexample]

cppverify::proof void algebra(int n, int m)
  cppverify::pre(0 <= n && n <= m)
  cppverify::post(below(n).subset_of(below(m)))
  cppverify::post(below(n).unite(below(m)) == below(m))
  cppverify::post(below(n).insert(n) == below(n + 1))
{
}
// CHECK: Verified: algebra

cppverify::proof void wrong_algebra(int n)
  cppverify::pre(0 <= n)
  cppverify::post(below(n).insert(n + 1) == below(n + 1))
{
}
// CHECK: error: verification failed: wrong_algebra [postcondition] [backend=z3] [reason=counterexample]
// CHECK: note: counterexample: n = 0

// The elements of a buffer that are zero: a set that reads memory.
cppverify::spec set zeros(const int *a, int n) {
  return cppverify::set_of(k, 0, n, a[k] == 0);
}

void clear_one(int *a, int n, int i)
  cppverify::pre(cppverify::valid(a, n) && 0 <= i && i < n)
  cppverify::modifies(a[i])
  cppverify::post(zeros(a, n) == cppverify::old(zeros(a, n)).insert(i))
{
  a[i] = 0;
}
// CHECK: Verified: clear_one

void clear_one_wrong(int *a, int n, int i)
  cppverify::pre(cppverify::valid(a, n) && 0 <= i && i < n)
  cppverify::modifies(a[i])
  cppverify::post(zeros(a, n) == cppverify::old(zeros(a, n)))
{
  a[i] = 0;
}
// CHECK: error: verification failed: clear_one_wrong [postcondition] [backend=z3] [reason=counterexample]

int read_only(const int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 < n)
  cppverify::post(cppverify::result == (zeros(a, n).contains(0) ? 1 : 0))
{
  return a[0] == 0 ? 1 : 0;
}
// CHECK: Verified: read_only

// The condition is evaluated at every candidate, so it is checked there, as
// the body of a quantifier is: its operations and its reads.
int direct_ok(int d)
  cppverify::pre(d == 40)
{
  cppverify::check(!cppverify::set_of(k, 0, 10, 100 / (k - d) > 3).contains(11));
  cppverify::ghost cppverify::set s = cppverify::set_of(k, k == d);
  cppverify::check(s.contains(40) && !s.contains(41));
  return 0;
}
// CHECK: Verified: direct_ok

int memory(const int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && n > 2)
{
  cppverify::check(cppverify::set_of(k, 0, n + 1, a[k] == 0).contains(1));
  return 0;
}
// CHECK: error: verification failed: memory [bounds] [backend=z3] [reason=counterexample]

int shifts_ok(unsigned a)
{
  cppverify::check(!cppverify::set_of(k, 0, 32, (a >> k) != 0).contains(32));
  return 0;
}
// CHECK: Verified: shifts_ok

// The same condition, up to the name of its variable, is the same set.
cppverify::proof void same(int n)
  cppverify::post(cppverify::set_of(k, 0, n, k % 3 == 0) == cppverify::set_of(j, 0, n, j % 3 == 0))
{
}
// CHECK: Verified: same

template <class T> cppverify::spec set upto(T n) { return cppverify::set_of(k, 0, n, true); }
cppverify::proof void in_template()
  cppverify::post(upto<int>(4).contains(3) && !upto<long>(4).contains(4))
{
}
// CHECK: Verified: in_template

// A ghost set built element by element is a comprehension.
void ghost_loop(int n)
  cppverify::pre(0 <= n && n < 1000)
{
  cppverify::ghost set seen = cppverify::set_empty();
  for (int i = 0; i < n; i = i + 1)
    cppverify::invariant(0 <= i && i <= n)
    cppverify::invariant(seen == cppverify::set_of(k, 0, i, true))
    cppverify::decreases(n - i)
  {
    cppverify::ghost { seen = seen.insert(i); }
  }
  cppverify::check(seen == cppverify::set_of(k, 0, n, true));
}
// CHECK: Verified: ghost_loop
