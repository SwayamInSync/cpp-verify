// RUN: %clang -std=c++17 -fverify-contracts -fsyntax-only %s
// RUN: %cpp-verify %s -- 2>&1 | FileCheck %s

struct LocalRecord {
  int field;
};

int old_do_local_field()
  cppverify::post(cppverify::result == 2)
{
  LocalRecord local;
  do {
    local.field = 2;
  } while (false)
    cppverify::invariant(cppverify::old(local.field) == 2);
  return local.field;
}

// A local has its current value inside cppverify::old.
// CHECK: warning: old_do_local_field: cppverify::old has no effect here: 'local' is a local variable
// CHECK: Verified: old_do_local_field
