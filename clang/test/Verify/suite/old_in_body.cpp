// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s

// cppverify::old in a check or in ghost code of a body is the function-entry
// state, as in a postcondition: a lemma can be applied to what a buffer held
// before the function wrote it.

// A local has no value at function entry; this is reported before any
// function is verified.
// CHECK: error: local: cppverify::old(...) cannot refer to local variable without a function-entry state: y

void inc(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100)
  cppverify::modifies(*p)
  cppverify::post(*p == cppverify::old(*p) + 1)
{
  *p = *p + 1;
  cppverify::check(*p == cppverify::old(*p) + 1);
}
// CHECK: Verified: inc

void inc_wrong(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100)
  cppverify::modifies(*p)
{
  *p = *p + 1;
  cppverify::check(*p == cppverify::old(*p));
}
// CHECK: error: verification failed: inc_wrong [assertion] [backend=z3] [reason=counterexample]

// A parameter has its entry value, whatever the body assigned to it.
int param(int x)
  cppverify::pre(x < 100)
{
  x = x + 1;
  cppverify::check(x == cppverify::old(x) + 1);
  return x;
}
// CHECK: Verified: param

int param_wrong(int x)
  cppverify::pre(x < 100)
{
  x = x + 1;
  cppverify::check(x == cppverify::old(x));
  return x;
}
// CHECK: error: verification failed: param_wrong [assertion] [backend=z3] [reason=counterexample]

int ghost_snapshot(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100)
  cppverify::modifies(*p)
{
  *p = *p + 1;
  cppverify::ghost int before = cppverify::old(*p);
  cppverify::ghost { cppverify::check(before + 1 == *p); }
  return *p;
}
// CHECK: Verified: ghost_snapshot

cppverify::proof void doubled(int a)
  cppverify::pre(0 <= a && a < 1000)
  cppverify::post(a + a == 2 * a)
{
}
// CHECK: Verified: doubled

// The lemma is about the old contents, for every element at once.
void twice(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 <= n)
  cppverify::pre(cppverify::forall(j, 0, n, 0 <= a[j] && a[j] < 1000))
  cppverify::modifies(a[0 : n])
  cppverify::post(cppverify::forall(j, 0, n, a[j] == 2 * cppverify::old(a[j])))
{
  for (int i = 0; i < n; i = i + 1)
    cppverify::invariant(0 <= i && i <= n)
    cppverify::invariant(cppverify::forall(j, 0, i, a[j] == cppverify::old(a[j]) + cppverify::old(a[j])))
    cppverify::invariant(cppverify::forall(j, i, n, a[j] == cppverify::old(a[j])))
    cppverify::modifies(a[0 : n])
    cppverify::decreases(n - i)
  {
    a[i] = a[i] + a[i];
  }
  cppverify::check(cppverify::forall(j, 0, n, a[j] == 2 * cppverify::old(a[j]))) by {
    doubled(cppverify::old(a[j]));
  }
}
// CHECK: Verified: twice

int local(int x)
  cppverify::pre(x < 100)
{
  int y = x;
  y = y + 1;
  cppverify::check(cppverify::old(y) == y);
  return y;
}

// In a function without a contract the entry would be its caller's.
static void helper(int *p) {
  *p = *p + 1;
  cppverify::check(*p == cppverify::old(*p) + 1);
}

void calls_helper(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100)
  cppverify::modifies(*p)
{
  helper(p);
}
// CHECK: calls_helper
// CHECK-SAME: helper has no contract and uses cppverify::old

// In a calc, as in the check it stands for.
void calc_inc(int *p)
  cppverify::pre(cppverify::valid(p, 1) && 0 <= *p && *p < 100)
  cppverify::modifies(*p)
{
  *p = *p + 1;
  cppverify::calc {
    *p;
    == cppverify::old(*p) + 1;
    > cppverify::old(*p);
  }
}
// CHECK: Verified: calc_inc

void bump(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 100)
  cppverify::modifies(*p)
  cppverify::post(*p == cppverify::old(*p) + 1)
{
  *p = *p + 1;
}
// CHECK: Verified: bump

// After a call that writes *p.
void after_call(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 50)
  cppverify::modifies(*p)
{
  bump(p);
  cppverify::check(*p == cppverify::old(*p) + 1);
}
// CHECK: Verified: after_call

void after_call_wrong(int *p)
  cppverify::pre(cppverify::valid(p, 1) && *p < 50)
  cppverify::modifies(*p)
{
  bump(p);
  cppverify::check(*p == cppverify::old(*p));
}
// CHECK: error: verification failed: after_call_wrong [assertion]

// After the parameter itself was moved: its entry value, and what that
// pointed to.
int moved(const int *p)
  cppverify::pre(cppverify::valid(p, 2) && p[0] == 3 && p[1] == 7)
{
  p = p + 1;
  cppverify::check(*p == 7 && cppverify::old(*p) == 3 && cppverify::old(p) + 1 == p);
  return *p;
}
// CHECK: Verified: moved

int moved_wrong(const int *p)
  cppverify::pre(cppverify::valid(p, 2) && p[0] == 3 && p[1] == 7)
{
  p = p + 1;
  cppverify::check(cppverify::old(*p) == 7);
  return *p;
}
// CHECK: error: verification failed: moved_wrong [assertion]

// In a loop body, after the loop has forgotten what it wrote before.
void in_loop(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 <= n)
  cppverify::pre(cppverify::forall(j, 0, n, a[j] < 100))
  cppverify::modifies(a[0 : n])
{
  for (int i = 0; i < n; i = i + 1)
    cppverify::invariant(0 <= i && i <= n)
    cppverify::invariant(cppverify::forall(j, i, n, a[j] == cppverify::old(a[j])))
    cppverify::modifies(a[0 : n])
    cppverify::decreases(n - i)
  {
    a[i] = a[i] + 1;
    cppverify::check(cppverify::forall(j, i, i + 1, a[j] == cppverify::old(a[j]) + 1));
    cppverify::check(cppverify::forall(j, i + 1, n, a[j] == cppverify::old(a[j])));
  }
}
// CHECK: Verified: in_loop
