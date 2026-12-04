// RUN: %clang -std=c++17 -fverify-contracts -fsyntax-only %s
// RUN: %cpp-verify %s -- 2>&1 | FileCheck %s

int old_do_local()
  cppverify::post(cppverify::result == 1)
{
  int local;
  do {
    local = 1;
  } while (false)
    cppverify::invariant(cppverify::old(local) == 1);
  return local;
}

// A local has its current value inside cppverify::old.
// CHECK: warning: old_do_local: cppverify::old has no effect here: 'local' is a local variable
// CHECK: Verified: old_do_local
