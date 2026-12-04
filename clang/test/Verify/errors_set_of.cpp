// RUN: %clang_cc1 -std=c++17 -fverify-contracts -verify %s
// RUN: %clang_cc1 -std=c++17 -fverify-contracts -ast-print %s -verify | FileCheck %s
//
// cppverify::set_of exists only for verification.

int executable(int n) {
  return cppverify::set_of(k, 0, n, k == 0).contains(1); // expected-error {{cppverify::set_of exists only for verification and cannot be used in executable code; use it in a contract, ghost block, or spec or proof function}} expected-error {{the cppverify operation 'contains' exists only for verification}}
}

cppverify::spec cppverify::set fine(int n) { return cppverify::set_of(k, k == n); }
cppverify::spec cppverify::set ranged(int n) { return cppverify::set_of(k, 0, n, k % 2 == 0); }
// CHECK: return cppverify::set_of(k, k == n);
// CHECK: return cppverify::set_of(k, 0, n, k % 2 == 0);

cppverify::spec cppverify::set bad_bound(int *p) {
  return cppverify::set_of(k, p, 3, true); // expected-error {{quantifier bound must have integer type}}
}

// A bare set_of is the program's own.
int set_of(int a, int b) { return a + b; }
int calls_own(int n) { return set_of(n, 1); }
