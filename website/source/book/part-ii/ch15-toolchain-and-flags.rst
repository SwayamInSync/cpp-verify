Chapter 15 — Toolchain and flags
================================

Tools
-----

.. list-table::
   :header-rows: 1
   :widths: 28 72

   * - Tool
     - Role
   * - ``cpp-verify``
     - Verify-only driver
   * - ``clang++ -fverify-contracts``
     - Parse contracts + verify (parallel) + compile
   * - ``clang++ -fno-verify``
     - Light check — contracts on, skip the solver

Two axes
--------

Contract behaviour is two independent switches (full reference and a quick-lookup
table: :doc:`../../language/tooling`):

- **Contract language** — ``-fverify-contracts`` / ``-fno-verify-contracts`` (default
  off). The master switch: enables the constructs and the codegen stripping. With it
  off, the file is plain C++ and the verifier never runs.
- **Run the prover** — ``-fno-verify`` (the verifier runs by default once contracts
  are on). There is no ``-fverify`` — it would just be the default.

``-fno-verify`` **implies ``-fverify-contracts``** (unless ``-fno-verify-contracts``
is given), so a lone ``-fno-verify`` is a fast **light check**: it validates C++ and
contract syntax *and* contract semantics, but not your logic — handy for editors,
CI pre-flight, and LLM/agent loops.

Verification in a build
-----------------------

The flags go to the targets whose code has contracts, as any compiler flag
does; in CMake:

.. code-block:: cmake

   target_compile_options(app PRIVATE -fverify-contracts -fverify-jobs=2
     -fverify-cache=${CMAKE_BINARY_DIR}/cppverify-cache -fverify-report)

A failure stops the build and writes no object, a file without contracts
says nothing, the proof cache spares the solver what did not change, and
each object's results are written beside it as JSON Lines. ``-fno-verify``
in place of ``-fverify-contracts`` keeps a development build fast. The
reference lists every ``-fverify-*`` option
(:doc:`../../language/tooling`, "Options of a compilation").

Code that other compilers build
-------------------------------

Only this Clang knows the constructs. A header that GCC, MSVC, or upstream
Clang also compiles tests the macro ``__cppverify__``, which
``-fverify-contracts`` predefines, and wraps each construct in a macro that
is empty without it:

.. code-block:: cpp

   #ifdef __cppverify__
   #define CPPVERIFY(...) __VA_ARGS__
   #else
   #define CPPVERIFY(...)
   #endif

   inline int middle(int lo, int hi)
     CPPVERIFY(cppverify::pre(0 <= lo && lo <= hi))
     CPPVERIFY(cppverify::post(lo <= cppverify::result && cppverify::result <= hi))
   {
     return lo + (hi - lo) / 2;
   }

.. code-block:: text

   Verified: middle [backend=z3]

The other compilers read ``inline int middle(int lo, int hi) { ... }``. The
reference (:doc:`../../language/syntax`, "Headers shared with other
compilers") shows the other constructs and the version macros.

Other flags
-----------

- ``cpp-verify --quiet`` — print only failures, unresolved results, errors,
  and warnings, then the summary line that every text run ends with
  (``Summary: 12 verified, 1 failed in 3.2 s``)
- ``cpp-verify --verbose`` — also list each spec function that needs no
  check (``Verified: spec axiom: twice``), which the default leaves out
- ``cpp-verify --list-functions`` — list the functions a run would verify,
  with their locations and kinds, and verify none
- ``cpp-verify --function=PATTERN`` — report only the functions whose names
  match a glob pattern (repeatable), with the same verdicts as a whole run:
  what they rely on is verified too, and nothing else that is executable
- ``cpp-verify --time-report`` — after the verdicts, where the run and each
  function spent their time (lowering, solving, induction, certification,
  confirmation), the busiest function first; on a terminal a progress line
  counts the functions done (``--progress`` shows it anywhere)
- ``cpp-verify --contracts-out=FILE`` and ``clang++ -fverify-contracts-out=FILE``
  — record the contracts a file verifies and those it assumes from other
  files; ``cpp-verify --check-contracts RECORD...`` checks the records
  together (see :doc:`ch17-backends-modular-calls`)
- ``cpp-verify --confirm-bound=N`` — for a failure whose counterexample passes
  through a loop, unroll each loop up to ``N`` iterations (default 10, ``0``
  skips it) to find an execution that fails or prove that none does (see
  :doc:`ch16-when-verification-fails`)
- ``cpp-verify --max-failures=N`` — report the first ``N`` checks of a
  function that fail (``0``: every one), each with its own counterexample,
  instead of the first only; a check after a failure counts only when an
  execution that passes the failing checks before it fails it
- ``cpp-verify --backend={z3,cvc5,portfolio,race,bmc,lean}`` — verification
  engine: Z3 (the default), cvc5, both with agreement required
  (``portfolio``), both at once with the first proof or certified
  counterexample standing (``race``), bounded model checking, or Lean export
  (see :doc:`ch17-backends-modular-calls`)
- ``cpp-verify --cvc5-path=FILE`` — the cvc5 executable, for ``cvc5``,
  ``portfolio``, and ``race``
- ``cpp-verify --check-ub`` / ``--no-check-ub`` — the default memory checks
  (object bounds of accesses and pointer arithmetic) on or off; core
  definedness, enumeration ranges included, stays on (see
  :doc:`ch18-undefined-behavior`)
- ``cpp-verify --int-encoding={auto,integer,bitvector}`` — how machine
  integers reach the solver; every choice is exact, so only speed changes.
  ``auto`` and ``integer`` first try bit operations as functions known by a
  few true facts, which is what proves a loop over the words of a buffer
  (see :doc:`../../language/integers` and :doc:`ch14-pointers-frames-modifies`)
- ``cpp-verify --profile-quantifiers`` — for an unresolved quantified query,
  report how often each quantifier was instantiated (see
  :doc:`ch16-when-verification-fails`)
- ``cpp-verify --unroll=N`` — loop bound for BMC, which it selects
- ``cpp-verify --timeout=N`` — per-query solver timeout in ms (default 30000)
- ``cpp-verify --collection-timeout=N`` — per-query timeout for queries over
  sequences, sets, multisets, or maps (default twice ``--timeout``)
- ``cpp-verify --function-timeout=N`` — time all queries of one function may
  take together (default ten times ``--timeout``; ``0`` disables)
- ``cpp-verify --certify-timeout=N`` — time checking one counterexample
  against the true definitions may take (default half the query timeout;
  ``0`` lets it take the query's own time), so one slow model leaves time to
  others
- ``cpp-verify --solver-rlimit=N`` — deterministic per-query resource budget
  for Z3 and cvc5 (``0`` disables)
- ``cpp-verify --max-query-nodes=N`` — the expression nodes the verifier may
  build for one function: its proof obligations, and the facts about the
  specs they apply, a shared node once (default 4000000; ``0`` disables;
  ``query.size-limit``)
- ``cpp-verify --memory-limit=MB`` — the megabytes the solvers may use, Z3's
  queries together and each cvc5 process (default 8192; ``0`` disables;
  ``solver.memory-limit``)
- ``cpp-verify --jobs=N`` — solver workers shared by all functions (default
  the available physical cores, or ``CPPVERIFY_JOBS``; 1 for ``--backend=lean``)
- ``cpp-verify --proof-cache=DIR`` — keep proofs between runs: of single
  obligations, and of whole functions, which a later run does not verify
  again while nothing they depend on has changed
  (``--proof-cache-max-mb``, ``--proof-cache-max-entries`` bound it;
  ``--proof-cache-check`` verifies all the same and reports a record that
  differs from the verification)
- ``cpp-verify --diagnostics-format=json`` — emit versioned
  ``cppverify.diagnostic/2`` JSON Lines for results and compiler diagnostics,
  ending with a summary record; ``sarif`` prints one SARIF 2.1.0 log, and
  ``github`` the text with a GitHub Actions annotation for each error and
  warning
- ``cpp-verify --lean-out=FILE`` — write a standalone Lean scratch-pad
  (``--backend=lean``, which it selects)
- ``cpp-verify --lean-project=DIR`` — generate a preserved, pinned Lean project
  (``--backend=lean``, which it selects)
- ``cpp-verify --lean-fallback=DIR`` — export the obligations Z3 left unproved
  in unresolved functions to Lean (``--lean-fallback-scope=all`` exports every
  obligation of those functions)
- ``cpp-verify --lean-certify`` — kernel-check all active project proofs without
  admissions or undocumented proof axioms
- ``cpp-verify --dump-ir[=1,2,3,4]`` — dump VCR / passive / Obligation IR / Z3 layers
- ``cpp-verify --lower-only`` — construct and encode VCs without invoking Z3's
  satisfiability check
- ``cpp-verify --dump-smt2=DIR`` — write every query sent to Z3 or cvc5 as a
  script the solver runs on its own, with the answer cpp-verify got
- ``cpp-verify --obligation-out=FILE`` — write validated, versioned canonical
  obligation records with semantic hashes
- ``cpp-verify --obligation-in=FILE`` — validate and replay records through Z3,
  cvc5, the strict portfolio, lower-only dumps, or Lean scratch export without
  reparsing C++; records made
  by BMC retain and enforce their archived unroll bound. A proof is reported
  as ``Proved obligations``, since what a verdict rests on is not archived

IR layers
---------

1. VCR (control-flow IR)
2. Passive (SSA assume/assert)
3. Canonical Obligation IR (typed complete and ordered queries)
4. Z3 (SMT string)

Multiple layers are separated by ``======`` in the dump.

Use ``--lower-only`` with the dump flags when testing a lowering rule. The
frontend, VCR transforms, passive SSA, canonical obligation construction, and
Z3 encoding all run, including spec-axiom encoding, but ``Solver.check()`` does
not. ``Lowered`` therefore means “well-formed through backend encoding,” not
“proved.” This is stronger than ``clang++ -fno-verify``, which stops before the
verification IR pipeline.

Compiler flags table and IR dump details: :doc:`../../language/tooling`.

Engine API: :doc:`../../api/index`.
