// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s
// RUN: %if cvc5 %{ not %cpp-verify --jobs=1 --backend=cvc5 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=CVC5 %}

// Inside cppverify::old, memory and parameters are read in the function's
// entry state and a local variable has its current value, as in Dafny and
// Verus: old(a[j]) is what a[j] held at entry, for the j of this point.

// CHECK: warning: no_effect: cppverify::old has no effect here: 'y' is a local variable
// CHECK: error: through_ref: a local reference cannot be read inside cppverify::old; copy its value to a local first: r
// CHECK: error: local_array: a local variable whose address is taken cannot be read inside cppverify::old; copy it to another local first: idx

// CHECK: error: choose_old_at_binder: the condition of a cppverify::choose cannot read the entry state at its bound variable inside cppverify::old

// CVC5: Verified: at_index
// CVC5: verification failed: at_index_wrong
// CVC5: Verified: moved_local
// CVC5: verification failed: moved_local_wrong
// CVC5: Verified: witness

int at_index(int *a, int n, int i)
  cppverify::pre(cppverify::valid(a, n) && 0 <= i && i < n && a[i] < 100)
  cppverify::modifies(a[0 : n])
{
  int j = i;
  a[j] = a[j] + 1;
  cppverify::check(a[j] == cppverify::old(a[j]) + 1);
  return a[j];
}
// CHECK: Verified: at_index

int at_index_wrong(int *a, int n, int i)
  cppverify::pre(cppverify::valid(a, n) && 0 <= i && i < n && a[i] < 100)
  cppverify::modifies(a[0 : n])
{
  int j = i;
  a[j] = a[j] + 1;
  cppverify::check(a[j] == cppverify::old(a[j]));
  return a[j];
}
// CHECK: error: verification failed: at_index_wrong [assertion] [backend=z3] [reason=counterexample]

// The local is current: after j moves, old(a[j]) is another cell.
int moved_local(int *a)
  cppverify::pre(cppverify::valid(a, 2) && a[0] == 3 && a[1] == 7)
  cppverify::modifies(a[0 : 2])
{
  int j = 0;
  a[0] = 5; a[1] = 9;
  cppverify::check(cppverify::old(a[j]) == 3);
  j = 1;
  cppverify::check(cppverify::old(a[j]) == 7);
  return 0;
}
// CHECK: Verified: moved_local

int moved_local_wrong(int *a)
  cppverify::pre(cppverify::valid(a, 2) && a[0] == 3 && a[1] == 7)
  cppverify::modifies(a[0 : 2])
{
  int j = 0;
  a[0] = 5; a[1] = 9;
  j = 1;
  cppverify::check(cppverify::old(a[j]) == 3);
  return 0;
}
// CHECK: error: verification failed: moved_local_wrong [assertion] [backend=z3] [reason=counterexample]
// CHECK: note: counterexample: a = {{.*}}, j = 0 -> 1

// A local pointer: its current value, the entry memory.
int through_pointer(int *a)
  cppverify::pre(cppverify::valid(a, 2) && a[1] == 7)
  cppverify::modifies(a[0 : 2])
{
  int *q = a + 1;
  *q = 8;
  cppverify::check(*q == 8 && cppverify::old(*q) == 7);
  return 0;
}
// CHECK: Verified: through_pointer

// In a loop invariant the local has the value of that iteration.
void bump_all(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 <= n)
  cppverify::pre(cppverify::forall(k, 0, n, a[k] < 100))
  cppverify::modifies(a[0 : n])
  cppverify::post(cppverify::forall(k, 0, n, a[k] == cppverify::old(a[k]) + 1))
{
  for (int i = 0; i < n; i = i + 1)
    cppverify::invariant(0 <= i && i <= n)
    cppverify::invariant(cppverify::forall(k, 0, i, a[k] == cppverify::old(a[k]) + 1))
    cppverify::invariant(cppverify::forall(k, i, n, a[k] == cppverify::old(a[k])))
    cppverify::invariant(i == n || a[i] == cppverify::old(a[i]))
    cppverify::modifies(a[0 : n])
    cppverify::decreases(n - i)
  {
    a[i] = a[i] + 1;
  }
}
// CHECK: Verified: bump_all

// A ghost witness from choose indexes the entry state.
void witness(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 < n)
  cppverify::pre(cppverify::exists(k, 0, n, a[k] == 0))
  cppverify::modifies(a[0 : n])
{
  cppverify::ghost int w = cppverify::choose(k, 0, n, a[k] == 0);
  a[0] = 1;
  cppverify::check(0 <= w && w < n && cppverify::old(a[w]) == 0);
}
// CHECK: Verified: witness

struct Pair { int x; int y; };
int record_local(int *a)
  cppverify::pre(cppverify::valid(a, 4) && a[2] == 6)
  cppverify::modifies(a[0 : 4])
{
  Pair p; p.x = 2; p.y = 0;
  a[2] = 0;
  cppverify::check(cppverify::old(a[p.x]) == 6);
  return 0;
}
// CHECK: Verified: record_local

int no_effect(int x)
  cppverify::pre(x < 100)
{
  int y = x;
  y = y + 1;
  cppverify::check(cppverify::old(y) == y);
  return y;
}
// CHECK: Verified: no_effect

// A local stored in memory would be read in the entry memory, where it does
// not exist.
int through_ref(int *a)
  cppverify::pre(cppverify::valid(a, 2))
  cppverify::modifies(a[0 : 2])
{
  int &r = a[1];
  r = 8;
  cppverify::check(cppverify::old(r) == 8);
  return 0;
}
int local_array(int *a)
  cppverify::pre(cppverify::valid(a, 4) && a[2] == 6)
  cppverify::modifies(a[0 : 4])
{
  int idx[2] = {2, 3};
  a[2] = 0;
  cppverify::check(cppverify::old(a[idx[0]]) == 6);
  return 0;
}

// A choice is a function of the values its condition mentions, and the
// entry memory at every value of the bound variable is not one value.
void choose_old_at_binder(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 < n)
  cppverify::modifies(a[0 : n])
{
  a[0] = a[0] ^ 1;
  cppverify::ghost int w = cppverify::choose(k, 0, n, a[k] != cppverify::old(a[k]));
}

// The entry value at a local is one value.
void choose_old_at_local(int *a, int n)
  cppverify::pre(cppverify::valid(a, n) && 0 < n && a[0] == 4)
  cppverify::modifies(a[0 : n])
{
  int j = 0;
  a[0] = 5;
  cppverify::ghost int w = cppverify::choose(k, 4, 5, k == cppverify::old(a[j]));
  cppverify::check(w == 4);
}
// CHECK: Verified: choose_old_at_local
