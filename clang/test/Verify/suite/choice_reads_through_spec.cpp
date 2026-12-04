// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s

// A choose or a set comprehension is a function of the memory its condition
// reads, also where the condition reads it through a spec function or
// through another choice: a write to that memory may change it.

using cppverify::set;

cppverify::spec bool is_zero(const int *a, int k);
cppverify::spec set zeros(const int *a, int n) {
  return cppverify::set_of(k, 0, n, is_zero(a, k));
}
cppverify::spec bool is_zero(const int *a, int k) { return a[k] == 0; }

void same_after_write(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && n > 2 && a[1] == 0)
  cppverify::modifies(a[1])
  cppverify::post(zeros(a, n) == cppverify::old(zeros(a, n)))
{
  a[1] = 1;
}
// CHECK: error: verification failed: same_after_write [postcondition] [backend=z3] [reason=counterexample]

void member_after_write(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && n > 2 && a[1] == 0)
  cppverify::modifies(a[1])
  cppverify::post(zeros(a, n).contains(1))
{
  a[1] = 1;
}
// CHECK: error: verification failed: member_after_write [postcondition] [backend=z3] [reason=counterexample]

void removed_by_write(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && n > 2 && a[1] == 0)
  cppverify::modifies(a[1])
  cppverify::post(zeros(a, n) == cppverify::old(zeros(a, n)).remove(1))
{
  a[1] = 1;
}
// CHECK: Verified: removed_by_write

void kept_by_other_write(int *a, int *b, int n)
  cppverify::pre(cppverify::valid(a, n) && cppverify::valid(b, 1) && n > 2)
  cppverify::modifies(*b)
  cppverify::post(zeros(a, n) == cppverify::old(zeros(a, n)))
{
  *b = 1;
}
// CHECK: Verified: kept_by_other_write

void choose_after_write(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && n == 3 && a[0] != 0 && a[1] == 0 && a[2] != 0)
  cppverify::modifies(a[0 : n])
{
  cppverify::ghost int x = cppverify::choose(k, 0, n, is_zero(a, k));
  cppverify::check(x == 1);
  a[1] = 1;
  a[2] = 0;
  cppverify::ghost int y = cppverify::choose(k, 0, n, is_zero(a, k));
  cppverify::check(y == 1);
}
// CHECK: error: verification failed: choose_after_write [assertion] [backend=z3] [reason=counterexample]

// Through a comprehension inside the condition.
void nested_after_write(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && n > 2 && a[1] == 0)
  cppverify::modifies(a[1])
{
  cppverify::ghost set before =
      cppverify::set_of(j, 0, n, cppverify::set_of(k, 0, n, a[k] == 0).contains(j));
  a[1] = 1;
  cppverify::ghost set after =
      cppverify::set_of(j, 0, n, cppverify::set_of(k, 0, n, a[k] == 0).contains(j));
  cppverify::check(before == after);
}
// CHECK: error: verification failed: nested_after_write [assertion] [backend=z3] [reason=counterexample]
