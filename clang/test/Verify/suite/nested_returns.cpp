// RUN: not %cpp-verify --jobs=1 %s -- -std=c++17 2>&1 | FileCheck %s
// RUN: %cpp-verify --jobs=1 --function=classify --lower-only --dump-ir=2 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=PASSIVE
// RUN: %if cvc5 %{ not %cpp-verify --jobs=1 --backend=cvc5 %s -- -std=c++17 2>&1 | FileCheck %s --check-prefix=CVC5 %}

// A branch that may return leaves two ways to reach what follows it. Each
// path condition is named once where it is formed, and what lies under it
// refers to the name, so a function grows with its statements and not with
// how many such branches it has passed. Written out, the conditions of
// these functions would double with every line.

// PASSIVE: define __path_1
// PASSIVE: define __path_2

int classify(int a, int b)
  cppverify::post(cppverify::result == -1 ||
                  (0 <= cppverify::result && cppverify::result < 24 &&
                   b == cppverify::result && a > cppverify::result))
{
  if (a > 0) { if (b == 0) return 0; }
  if (a > 1) { if (b == 1) return 1; }
  if (a > 2) { if (b == 2) return 2; }
  if (a > 3) { if (b == 3) return 3; }
  if (a > 4) { if (b == 4) return 4; }
  if (a > 5) { if (b == 5) return 5; }
  if (a > 6) { if (b == 6) return 6; }
  if (a > 7) { if (b == 7) return 7; }
  if (a > 8) { if (b == 8) return 8; }
  if (a > 9) { if (b == 9) return 9; }
  if (a > 10) { if (b == 10) return 10; }
  if (a > 11) { if (b == 11) return 11; }
  if (a > 12) { if (b == 12) return 12; }
  if (a > 13) { if (b == 13) return 13; }
  if (a > 14) { if (b == 14) return 14; }
  if (a > 15) { if (b == 15) return 15; }
  if (a > 16) { if (b == 16) return 16; }
  if (a > 17) { if (b == 17) return 17; }
  if (a > 18) { if (b == 18) return 18; }
  if (a > 19) { if (b == 19) return 19; }
  if (a > 20) { if (b == 20) return 20; }
  if (a > 21) { if (b == 21) return 21; }
  if (a > 22) { if (b == 22) return 22; }
  if (a > 23) { if (b == 23) return 23; }
  return -1;
}
// CHECK: Verified: classify
// CVC5: Verified: classify

// The same with one branch returning the wrong value: the counterexample
// takes that branch.
int misclassify(int a, int b)
  cppverify::post(cppverify::result == -1 ||
                  (0 <= cppverify::result && cppverify::result < 24 &&
                   b == cppverify::result && a > cppverify::result))
{
  if (a > 0) { if (b == 0) return 0; }
  if (a > 1) { if (b == 1) return 1; }
  if (a > 2) { if (b == 2) return 2; }
  if (a > 3) { if (b == 3) return 3; }
  if (a > 4) { if (b == 4) return 4; }
  if (a > 5) { if (b == 5) return 5; }
  if (a > 6) { if (b == 6) return 6; }
  if (a > 7) { if (b == 7) return 7; }
  if (a > 8) { if (b == 8) return 8; }
  if (a > 9) { if (b == 9) return 9; }
  if (a > 10) { if (b == 10) return 10; }
  if (a > 11) { if (b == 11) return 11; }
  if (a > 12) { if (b == 12) return 12; }
  if (a > 13) { if (b == 13) return 13; }
  if (a > 14) { if (b == 14) return 14; }
  if (a > 15) { if (b == 15) return 15; }
  if (a > 16) { if (b == 16) return 16; }
  if (a > 17) { if (b == 17) return 18; }
  if (a > 18) { if (b == 18) return 18; }
  if (a > 19) { if (b == 19) return 19; }
  if (a > 20) { if (b == 20) return 20; }
  if (a > 21) { if (b == 21) return 21; }
  if (a > 22) { if (b == 22) return 22; }
  if (a > 23) { if (b == 23) return 23; }
  return -1;
}
// CHECK: error: verification failed: misclassify [postcondition] [backend=z3] [reason=counterexample]
// CHECK: note: counterexample: a = {{[0-9]+}}, b = 17, result = 18
// CHECK: note: returns 18
// CVC5: error: verification failed: misclassify [postcondition] [backend=cvc5] [reason=counterexample]
// CVC5: note: counterexample: a = {{[0-9]+}}, b = 17, result = 18

// A branch the failure does not depend on is not decided by the
// counterexample, under other branches too.
int undecided(bool first, bool second, bool third)
  cppverify::post(cppverify::result == 0)
{
  if (first) {
    if (second) {
      if (third) {
      } else {
      }
    }
  }
  return 1;
}
// CHECK: error: verification failed: undecided [postcondition] [backend=z3] [reason=counterexample]
// CHECK: note: counterexample: result = 1
// CHECK: note: perhaps takes the true branch (the counterexample does not decide whether this step is taken)

// A loop inside nested branches, and a return from inside it.
int find(const int *p, int n, int x, bool forward, bool enabled)
  cppverify::pre(cppverify::valid(p, n) && 0 <= n && n <= 100)
  cppverify::post(cppverify::result == -1 || (0 <= cppverify::result && cppverify::result < n && p[cppverify::result] == x))
{
  if (enabled) {
    if (forward) {
      for (int i = 0; i < n; i = i + 1)
        cppverify::invariant(0 <= i && i <= n)
        cppverify::decreases(n - i)
      {
        if (p[i] == x)
          return i;
      }
    } else {
      if (n > 0) {
        if (p[n - 1] == x)
          return n - 1;
      }
    }
  }
  return -1;
}
// CHECK: Verified: find
// CVC5: Verified: find
