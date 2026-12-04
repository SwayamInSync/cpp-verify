Chapter 16 — When verification fails
====================================

A failed proof means the verifier found inputs or paths that break your stated properties—treat
that as actionable feedback on the code, the contracts, or both.

Understanding the report
------------------------

A failure is a compiler error at the check that fails, with its kind
(``[postcondition]``, ``[overflow]``, ...) and the source line, the part that
fails underlined: the conjunct of a clause that is false, the operation that
overflows, or for a callee's precondition the call, with a note at the
callee's clause that does not hold there (see
:doc:`../../language/tooling`). Its notes give the **counterexample**: first the values
by their source names, each variable with the values it takes along the path
(``c = 0 -> 1``), then each step of that path at its line, as Clang's static
analyzer reports a path: the branches it takes, the calls with their
arguments, the loops it enters and leaves, the memory it writes, the objects
it creates and ends, and the value it returns. Use those values and steps to
see which assumption or branch is wrong. Values that the solver's model does
not determine remain ``<unknown>``; CppVerify does not complete the model by
inventing them.
``clang++ -fverify-contracts`` reports the same errors and notes as its own
diagnostics.

For editor, CI, and agent integration, run:

.. code-block:: bash

   cpp-verify --diagnostics-format=json file.cpp

Each verification result is one ``cppverify.diagnostic/2`` JSON object with a
stable reason code, backend and optional BMC bound, the function and where it
is declared, the source range of the failing expression (to the column after
its last character), obligation ID/kind, typed model values, the
counterexample and each step of the path as the text prints them, and the
trace. An unknown model value is JSON ``null``. An undetermined path guard is
``"active": null`` rather than an arbitrary branch choice. The compiler's own
errors and warnings are records too, and a summary record ends the run. IR
dumps intentionally make the stream mixed. Malformed display bytes are
replaced with the Unicode replacement character, so JSON output remains valid
UTF-8.

In a GitHub workflow, ``--diagnostics-format=sarif`` writes a SARIF log that
``github/codeql-action/upload-sarif`` turns into code-scanning alerts, each
failure with its path, and ``--diagnostics-format=github`` annotates the
failing lines of a pull request directly (see :doc:`../../language/tooling`).

A counterexample after a loop is only as real as the loop's invariants. At
the loop, the verifier knows what the invariants say and nothing else, so a
loop with too weak an invariant fails a correct function:

.. code-block:: cpp

   namespace cv = cppverify;

   int count_up(int n)
     cv::pre(n >= 0 && n <= 5)
     cv::post(cv::result == n)
   {
     int c = 0;
     while (c < n)
       cv::decreases(n - c)
     {
       c = c + 1;
     }
     return c;
   }

.. code-block:: text

   count_up.cpp:5:23: error: verification failed: count_up [postcondition] [backend=z3] [reason=counterexample]
       5 |   cv::post(cv::result == n)
         |            ~~~~~~~~~~~^~~~
   count_up.cpp:5:23: note: counterexample: n = 0, c = 0 -> 1, result = 1
   count_up.cpp:8:3: note: enters the loop
       8 |   while (c < n)
         |   ^
   count_up.cpp:8:3: note: leaves the loop
   count_up.cpp:13:3: note: returns 1
      13 |   return c;
         |   ^
   note: the counterexample's state at the loop at 8:3 is any state its invariants allow, not necessarily one an execution reaches
   note: no execution fails this check: every loop ends within 5 iterations, and unrolling proves it there; the loops' invariants are too weak for an unbounded proof

The first note says where the counterexample's state comes from; the second
is what unrolling the loop found about the same check (``--confirm-bound``,
10 iterations by default): here, that every execution passes it, so the
invariant is what is missing (``cv::invariant(0 <= c && c <= n)``). When
unrolling finds an execution that fails the check, the note gives that
execution and the number of iterations, and the bug is in the code or the
contract, not in the invariant. When the check fails only in executions that
fail an earlier check first, the note names that check: fix it first.

The search is quick by design: it takes at most a sixth of the query timeout,
5 s by default. On a loop whose unrolling is expensive it may end before the
bound, and the note then says how far it got (``no execution fails this check
within 3 iterations of each loop; the search ran out of time there``). A
larger ``--timeout`` gives it more time.

A function reports its first failing check. To see every one, each with its
own counterexample, run ``cpp-verify --max-failures=0``: a check after a
failure is reported only when some execution that passes the earlier failing
checks fails it, so each line is a bug of its own.

An undecided query is different from a counterexample. ``Unresolved`` with
reason ``solver.timeout``, ``solver.resource-limit``, ``solver.memory-limit``,
or ``solver.unknown`` means Z3 timed out, exhausted an explicit resource/query
budget, reached the memory ``--memory-limit`` gives it, or entered a fragment
it could not decide, often because the VC combines quantifiers with heap
arrays. CppVerify may retry smaller ordered obligations, but if those also
remain undecided it reports the function ``Unresolved``. It never treats solver
uncertainty as success.

A recursive spec applied beyond its unfolding fuel, or a spec you ``cppverify::hide``, is
an opaque value that a solver model may choose freely, so a model is a
counterexample only if it still fails under the spec's real definition.
CppVerify checks every model from every solver against the definitions. When
the check refutes it, CppVerify gives the solver the definition at the
disputed arguments and solves again, which can also prove the obligation. If
that does not settle the query, the result is not verified with reason
``spec.fuel`` rather than a counterexample. Before reporting it, the verifier
tries to prove the goal by induction on its own (section "Automatic
induction" of :doc:`ch13-spec-and-proof-functions`); the message names the
inductions it tried, as ``induction following fibo and induction on n did not
prove it``, and for a proof function shows a body to start a proof by
induction from. When the solver's counterexamples need the spec at ever
larger arguments, the message says no finite unfolding settles it: the goal
needs an induction the verifier did not find, often one over a stronger
statement, and the fix is a lemma (that section works through one).
Otherwise raise ``cppverify::reveal_with_fuel``, bound the argument, or state a lemma.

When the solver proposes a counterexample whose spec values its check cannot
compute, such as ``fibo(1000000000)``, the verifier tries to confirm it by a
proof at that input, from facts that are proved: the postconditions of specs
and the contracts of ``cppverify::proof`` functions that are established, each lemma
with every assumption its own proof made (section "Counterexamples too large
to compute" of :doc:`ch13-spec-and-proof-functions`). A confirmed
counterexample is a failure that says so (``confirmed by a proof at this
input that uses the contract of ...``). Otherwise the message shows the
proposed input and both possibilities: the claim is false there, or it is
true and needs a proof by induction. The verifier cannot tell these apart,
since neither the solver's proposal nor the missing value decides it; prove
the claim if you believe it, or state the lemma that refutes it if you do
not. JSON gives the proposed input as ``unchecked_counterexample``. For a
hidden spec the reason is
``spec.hidden``: the definition would settle the query, but ``cppverify::hide`` keeps it
out of proofs, so reveal it or state a lemma. A model that cannot be checked
within the checker's limits is reported as ``counterexample.unchecked``: for
quantifiers, that is a body that multiplies or divides bound variables, or
applies a spec to one at infinitely many values that matter. Nested
quantifiers over linear terms and reads, such as "every element has a larger
one", are always checked. For an inductive predicate that the
counterexample needs false, the message names the application
(``whether odd(4) holds``): a proved postcondition of the predicate that
excludes those arguments lets the checker decide it. A counterexample
checked with such a postcondition rests on it: while that postcondition is
not established, the failure is reported as unresolved with reason
``spec.post``.

An inductive predicate is seen through its unfolding at each application a
proof names. When a verdict still depends on it, the verifier unfolds the
applications inside those unfoldings as well, one level more at a time, up
to four levels, before it reports one of the reasons above. A claim that
needs the predicate false where its derivations go round a cycle is
``spec.fuel`` with ``every counterexample found needs P(...) to hold, but no
derivation shows it``: every unfolding holds just as well of a predicate
true on the cycle, so no unfolding settles it, and a postcondition
``!cppverify::result || Q`` or a lemma proved by induction is the fix.
``backend.invalid-result`` is different: the solver's answer contradicts the
query or a fact the verifier gave it, which is a solver fault and says
nothing about your program.

To report such a fault, or a query a solver takes too long on, to the
solver's developers, run with ``--dump-smt2=DIR``: every query is written to
``DIR`` as a script that ``z3 FILE`` or ``cvc5 FILE`` runs on its own, named
by the function and the obligation (``clamp-14e9c9/postcondition-5-23...``),
and ending with the answer cpp-verify got (see
:doc:`../../language/tooling`). The file is the report: it needs neither
cpp-verify nor your source.

Every reason code at a glance
-----------------------------

Every result that is not a proof carries one stable reason code (text
``[reason=...]``, JSON ``"reason"``). What it means and what to do:

.. list-table::
   :header-rows: 1
   :widths: 30 70

   * - Reason
     - Meaning, and what to do
   * - ``counterexample``
     - A failure: the counterexample holds under the true definitions.
       Fix the code or the contract.
   * - ``counterexample.unchecked``
     - The solver found a model the checker could not confirm within its
       limits (``--certify-timeout`` among them). Bound the inputs, or raise
       the limit.
   * - ``spec.fuel``
     - Every counterexample relies on a recursive spec or an inductive
       predicate beyond what unfolding settles, the automatic inductions did
       not prove the goal, and no proved fact confirms a counterexample.
       Raise ``cppverify::reveal_with_fuel``, bound the argument, or prove the property
       by induction (a lemma, or a postcondition ``!cppverify::result || Q`` on a
       predicate); the message names the inductions tried and the input the
       solver proposed.
   * - ``spec.hidden``
     - The proof needs a definition that is hidden (``cppverify::hide``, or a spec of
       the function's cluster at an equal measure). Reveal it, or give it a
       lower measure.
   * - ``spec.termination``
     - The proof relies on a spec whose termination check did not pass.
   * - ``spec.post``
     - The proof relies on a spec's postcondition that is not established.
   * - ``spec.reads``
     - The proof relies on a spec's ``cppverify::reads`` frame that is not established.
   * - ``spec.inductive``
     - The proof relies on an inductive predicate whose rules did not all
       hold.
   * - ``proof.cycle``
     - Proofs rest on each other without a shared measure. Give them
       ``cppverify::decreases`` clauses of one length (chapter 13).
   * - ``callee.contract``
     - The proof relies on a callee contract nothing establishes. Fix the
       callee, or mark a library declaration ``[[cppverify::trusted]]``.
   * - ``decreases.missing``
     - A loop has no termination measure. Add ``cppverify::decreases``, or
       ``cppverify::decreases(*)``.
   * - ``construct.unsupported``
     - The function uses a construct the verifier does not represent (an
       error points at it), relies on a spec that does, or the failed
       obligation stands for a construct it does not model; the message
       names it.
   * - ``solver.timeout``
     - A query, or the function's whole budget, ran out of time. Raise
       ``--timeout`` or ``--function-timeout``, or help the proof.
   * - ``solver.unknown``
     - The solver gave up without a verdict, or was stopped because the
       other solver of ``--backend=race`` settled the function.
   * - ``solver.resource-limit``
     - ``--solver-rlimit`` was reached.
   * - ``solver.memory-limit``
     - A solver reached ``--memory-limit``: Z3's queries, which share it, or
       a cvc5 process. Raise the limit, run fewer ``--jobs``, or help the
       proof (a matching loop takes memory until it is stopped).
   * - ``solver.unavailable``
     - The solver (cvc5) is not installed; pass ``--cvc5-path``.
   * - ``solver.invocation-failed``, ``solver.malformed-output``
     - The cvc5 process could not run or printed something unexpected.
   * - ``backend.inconsistent-results``
     - Two solvers, or two queries, gave opposite decisive answers. Report
       it: it is a fault in a solver or in the verifier.
   * - ``backend.invalid-result``
     - A solver's answer contradicts the query or a fact it was given: a
       solver fault, which says nothing about the program.
   * - ``bmc.incomplete-bound``
     - ``BoundedSafe``: safe within ``--unroll`` iterations, but a loop can
       run longer. Raise the bound, or prove the loop with an invariant.
   * - ``query.size-limit``
     - The function's proof obligations, or the facts about the specs they
       apply, would be larger than ``--max-query-nodes``. Split the function
       into functions with contracts, lower ``cppverify::reveal_with_fuel``,
       or raise the limit.
   * - ``logic.unsupported``
     - The backend does not support a feature the query needs (Lean and
       collections, for example).
   * - ``encoding.failed``, ``obligation.invalid``, ``query.missing``
     - The verifier could not build or encode the query. Report it.
   * - ``lean.export-failed``
     - Lean export or certification could not complete.
   * - ``cache.corrupt``, ``cache.io-failed``
     - The proof cache could not be read; the proof is not taken from it.
   * - ``interrupted``
     - The run was stopped with Ctrl-C before the function's verification
       ended (``Interrupted: f``).

Other results that are not counterexamples:

- ``solver.timeout`` with ``the function's time (--function-timeout) is
  spent``: every query of the function together used its budget (ten times
  ``--timeout`` by default), so the remaining ones did not start. Split the
  function, help it with lemmas or assertions, or raise
  ``--function-timeout`` (``0`` disables it).
- ``decreases.missing``: a loop has no termination measure. Give it
  ``cppverify::decreases``, or ``cppverify::decreases(*)`` to allow divergence, after which the
  function and its callers report ``Verified ... [partial]``: proved for the
  executions that terminate.
- ``callee.contract``: the proof relies on a callee contract that nothing
  establishes: the callee's own verification failed, or the callee has a
  contract but no definition. Fix the callee first; for a library function
  whose contract you accept, mark the declaration ``[[cppverify::trusted]]``.
- ``spec.inductive``: the proof uses an inductive predicate whose rules (the
  generated proofs that its body and the predicate imply each other) did not
  all hold, so its unfolding is not a fact. The failing rule is reported on
  its own line, such as ``reach (introduction)``; it usually needs more
  ``--timeout``.
- ``proof.cycle``: the proof relies on facts whose own proofs rely on it,
  such as a spec's proof block that calls a lemma proved from that spec's
  postcondition. Each would hold only by the other. Give the functions
  ``cppverify::decreases`` clauses of one length that every call and application
  between them lowers (see chapter 13), so they are proved together by
  induction; or prove the lemma without the spec's postcondition, or move
  the reasoning into the block.
- ``construct.unsupported``: the failed obligation stands for a construct the
  verifier does not model, so it says nothing about the program. (Where the
  solver gives up on whether the construct is reached at all, the reason is
  the solver's, such as ``solver.timeout``, and the message names the
  construct after it.) The message
  names the construct, such as a pointer difference between two parameters'
  objects or a call that keeps a pointer to local storage. A function whose
  body or contract the verifier does not represent at all gets this reason
  too, with an error at the construct, and so does a function that relies on
  a spec it does not represent (``relies on choice, which uses a construct
  the verifier does not support``); the other functions of the file are
  verified (see :doc:`../../language/tooling`).
- ``[trusts=f]`` on a verified result: the proof relies on the contract of
  ``f``, marked ``[[cppverify::trusted]]`` (see
  :doc:`ch17-backends-modular-calls`).
- ``[vacuous]`` on a verified result, with a warning: no execution reaches
  the claim. See the next section.
- ``(its precondition is assumed, not checked, at calls from unverified g)``
  on a verified result: ``g`` is not verified (it has no contract, assertion,
  ghost code, or loop contract), so nothing checks that it establishes the
  precondition when it calls. The proof holds for every call that does; give
  ``g`` a contract to have its calls checked (JSON ``unverified_callers``).

When a proof is too easy
------------------------

An implication with a false premise is true. If no execution can reach a
claim, the verifier proves the claim, whatever it says. That happens when an
assumption contradicts itself or the program:

.. code-block:: cpp

   int never(int x)
     cv::pre(x > 0 && x < 0)       // no x satisfies this
     cv::post(cv::result == 42)
   {
     return 0;
   }

.. code-block:: text

   Verified: never [backend=z3] [vacuous]
   warning: never: the precondition is unsatisfiable, so every claim about it
     holds vacuously

``return 0`` "establishes" ``cppverify::result == 42`` because no call can reach it. The
mark is there so that such a result is never read as a proof. Every
``Verified`` result is checked at the places an assumption can enter: the
preconditions and type invariants, each behavior's assumption, and each call
of a trusted contract, whose postcondition is assumed without proof:

.. code-block:: cpp

   [[cppverify::trusted]] int impossible(int x)
     cv::post(cv::result > x && cv::result < x);

   int sometimes_calls(int x)
     cv::pre(x >= 0 && x <= 10)
     cv::post(cv::result >= 0)
   {
     if (x == 3) {
       int y = impossible(x);   // no result satisfies the contract
       return -1;               // so this "satisfies" result >= 0
     }
     return x;
   }

.. code-block:: text

   vacuity.cpp:1:28: Trusted: impossible (contract assumed, not verified)
   Verified: sometimes_calls [backend=z3] [vacuous] [trusts=impossible]
   vacuity.cpp:9:5: warning: sometimes_calls: the trusted contract of
     impossible contradicts the state of this call, so everything after it
     holds vacuously

A behavior whose assumption no admitted input satisfies is reported too: its
postconditions are never checked.

.. code-block:: cpp

   int clipped(int x)
     cv::pre(x >= 0 && x <= 10)
     cv::behavior(small, x < 5)
       cv::post(cv::result == x)
     cv::behavior(huge, x > 20)      // contradicts the precondition
       cv::post(cv::result == 1000)
     cv::behavior(large, x >= 5)
       cv::post(cv::result == x)
     cv::complete_behaviors
   {
     return x;
   }

.. code-block:: text

   Verified: clipped [backend=z3]
   vacuity.cpp:5:24: warning: clipped: behavior huge never applies: its
     assumption contradicts the preconditions, so its postconditions are
     never checked

Dead code alone is not flagged. A defensive branch such as ``if (p ==
nullptr) return -1;`` under ``cv::pre(p != nullptr)`` is unreachable for a good
reason, and every claim of the function is still checked on the paths that
remain. Only an assumption that removes the paths a claim needs is a
problem, and those are exactly the places checked above: a verified callee
returns, so ordinary calls cannot cut paths (a callee with
``cppverify::decreases(*)`` may not, and its callers are reported ``[partial]``).

One more kind of assumption can cut a path: the facts the verifier adds
about the specs a function applies. A spec's postcondition is assumed at
each application, a recursive spec is unfolded by its definition, an
inductive predicate by its rules, and a choice satisfies its condition.
Each is proved before any proof may use it, so each should be a theorem;
but if one were wrong, it could remove some paths and leave the others, and
no check above would notice, since the function's end is still reached.
Before 0.2 that happened: a spec that applied itself inside
``cppverify::choose`` skipped its termination check, its definition
contradicted itself at 7, and a function whose result was wrong exactly when
its argument was 7 verified without a mark. So for every verified function
that applies a spec, each branch, ``return``, loop body, and loop exit is
checked: whether every fact together closes it, and if so, whether the code
alone reaches it, with the specs' values left free and their facts removed
(the preconditions, callee contracts, invariants, and checks stay). A point
the code reaches and the facts close is reported, the first one only, since
the points after it share its cause:

.. cppverify-example: label tri

.. code-block:: cpp

   cv::spec int tri(int n)
     cv::decreases(n)
     cv::post(cv::result >= 0)
   {
     return n <= 0 ? 0 : tri(n - 1) + n;
   }

   int checked(int n, int t)
     cv::pre(0 <= n && n <= 100 && t == tri(n))
     cv::post(cv::result >= 0)
   {
     if (t < 0)      // tri's postcondition excludes this
       return -1;
     return t;
   }

.. code-block:: text

   Verified: spec decreases and post: tri
   Verified: checked [backend=z3]
   vacuity.cpp:12:3: warning: checked: the facts about tri contradict the path to
     the true branch here, which the code alone reaches, so every claim on that
     path holds vacuously; either the path cannot happen, and it is dead code,
     or a fact about tri is wrong

Here the path cannot happen: ``tri``'s postcondition is proved, and the
branch is dead. The result is not marked ``[vacuous]``, because the verifier
cannot tell the two cases apart; the warning says where to look. To keep the
branch, say why it is dead where it is, with a check, which is proved from
the same fact and then stays in the code's own reasoning:

.. cppverify-example: with tri

.. code-block:: cpp

   int stated(int n, int t)
     cv::pre(0 <= n && n <= 100 && t == tri(n))
     cv::post(cv::result >= 0)
   {
     cv::check(t >= 0);
     if (t < 0)
       return -1;
     return t;
   }

A branch that the preconditions close, as ``if (p == nullptr)`` above, or
that the definition of a spec without recursion closes (its body replaces
each application, so it is part of the code), is not reported. The search is
a warning's, not a proof's: a function's points share the time of one
vacuity check, about a second, so in a long function whose queries are slow
it may end before it reaches the point.

A finding that no execution reaches a claim rests on the facts its query
uses, as a proof does. When a result is ``Unresolved`` because one of those
facts is not established, the finding is dropped where the missing fact may
be its cause:

.. cppverify-example: fails contradictory
.. cppverify-example: unresolved relies_on_it

.. code-block:: cpp

   int contradictory(int x)
     cv::post(cv::result == x && cv::result == x + 1)   // no result satisfies this
   {
     return x;
   }

   int relies_on_it(int x)
     cv::post(cv::result == 7)
   {
     return contradictory(x);
   }

.. code-block:: text

   vacuity.cpp:2:42: error: verification failed: contradictory [postcondition] [backend=z3] [reason=counterexample]
       2 |   cv::post(cv::result == x && cv::result == x + 1)   // no result satisfies this
         |                               ~~~~~~~~~~~^~~~~~~~
   vacuity.cpp:2:42: note: counterexample: x = 2147483647, result = 2147483647
   vacuity.cpp:4:3: note: returns 2147483647
       4 |   return x;
         |   ^
   Unresolved: relies_on_it [backend=z3] [reason=callee.contract] (relies on the contract of contradictory, which is not established)

``relies_on_it`` proves its postcondition only because the contract of
``contradictory`` cannot hold, which is the problem to fix, and the reason
names it. Whether no execution reaches its end is a question about that
contract too, so it is not reported. A spec whose termination fails can
contradict itself the same way, and whether the solver notices is not a fact
about the program. A finding about the entry state alone is kept when what is
missing is a callee's contract, since no callee contract enters the entry
state: an unsatisfiable precondition is still reported, with ``[vacuous]``.
Before 0.2, ``relies_on_it`` was also reported ``[vacuous]``, with the warning
that no execution reaches its end.

Quantifiers that run away
-------------------------

A query that times out with quantifiers in it is often a matching loop: each
instance of a quantifier creates a term that triggers another instance. Run
with ``--profile-quantifiers`` to see which quantifier the solver kept
instantiating:

.. code-block:: text

   note: the quantifier at 43:7 was instantiated 2914 times, up to generation 41

The fix is usually a better trigger. ``cppverify::trigger(term)`` inside a quantifier body
makes ``term`` the pattern that instantiates it (see
:doc:`ch13-spec-and-proof-functions`); choose a term that the instance does not
recreate at a larger argument.

A requested proof cache is also fail-closed. ``cache.corrupt`` means an entry
did not exactly match its semantic/backend identity; ``cache.io-failed`` means a
requested entry could not be read. Neither is treated as a cache miss or a
proof. A failure to store a fresh proof is reported as cache-error telemetry
and does not erase that proof, and a failure to prune the cache once the run
has finished is a warning (``cannot prune the proof cache: ...``). Text diagnostics report
cache hits/queries, while JSON includes ``cache.hits``, ``cache.misses``, and
``cache.errors``.

For a deliberately invalid program, two outcomes are sound:

- ``error: verification failed`` means a counterexample was found and
  checked;
- ``Unresolved`` (with a reason code) means the verifier conservatively
  refused to certify it.

Only ``Verified``, ``Certified``, and ``Proved (z3+lean)`` (``Proved
(portfolio+lean)`` after the strict portfolio) are proof results.

``Lowered`` is not a fourth solver outcome. It is emitted only by
``cpp-verify --lower-only`` and says that Clang AST conversion, VCR, passive
SSA, canonical Obligation IR generation, and backend encoding succeeded without running
satisfiability. This is useful when isolating a frontend or lowering bug from a
slow quantified/heap query, but it never certifies the program.

``Exported`` is also not a proof result. A standalone Lean scratch-pad contains
``sorry``. An editable project separates generated semantics from preserved
user proofs, but its initial proof files are still admitted. Only
``--lean-certify`` compiling every active proof under the pinned toolchain,
with no ``sorry`` or undocumented proof axiom, reports ``Certified``.

For automation that remains unresolved, use:

.. code-block:: bash

   cpp-verify --lean-fallback=proof file.cpp
   # edit proof/CppVerify/User.lean and proof/CppVerify/Proofs/*/*.lean
   cpp-verify --lean-fallback=proof --lean-certify file.cpp

The first command remains non-success because export is not proof. It exports
only the obligations Z3 did not prove and reports the split, for example
``[z3: 18 of 20 proved; lean: 2 exported]``. Once those proofs kernel-check,
the function is ``Proved (z3+lean)``, or ``Certified`` when Lean checked every
obligation (with ``--lean-fallback-scope=all``, or when the solver proved none
on its own); it is never ``Verified``. A Z3 counterexample is not routed
through this fallback.

Trusting a new feature
----------------------

Do not use one successful Z3 result as the only implementation oracle. A
feature regression should combine:

- realistic C++ programs that must verify;
- nearby false programs that must be rejected;
- exact VCR and passive-SSA checks;
- critical typed Obligation IR and Z3-encoding checks;
- boundary cases for mathematical integers and machine integers.

This split answers two independent questions. ``--lower-only`` checks whether
the program became the intended formula. Ordinary verification checks whether
that formula is valid. A timeout can block the second answer without hiding a
malformed first answer.

Proof failure versus unsupported C++
------------------------------------

A source program can also be outside CppVerify's current semantic subset. That
is different from a failed proof:

- a **conversion/unsupported error** means the relevant C++ semantics are not
  modeled and verification stopped fail-closed;
- **verification failed** means the semantics were lowered and a
  counterexample violates an obligation;
- **Unresolved** means the obligation was lowered but automation did not
  decide it; its reason code says why.

Do not work around an unsupported diagnostic by replacing a C++ operation with
an unchecked integer or external axiom. Either reformulate the program within
the documented subset or add the missing semantics through Clang, VCR,
passivization, backend encoding, and positive/false-proof tests.

The full feature matrix, memory/object-model boundaries, missing induction and
solver tactics, performance work, library models, and raw-C++ readiness gates
are maintained in :doc:`../../language/limitations`.

Adjusting contracts
-------------------

.. list-table::
   :header-rows: 1
   :widths: 32 68

   * - Situation
     - Response
   * - Precondition too weak
     - Strengthen ``cppverify::pre`` so callers cannot supply bad inputs
   * - Postcondition too strong
     - Weaken ``cppverify::post`` or fix the implementation
   * - Loop invariant too weak
     - Add facts to ``cppverify::invariant`` so preservation holds
   * - Spec vs machine integers disagree
     - Use ``cppverify::spec`` for mathematical integers; ``constexpr`` for machine semantics
   * - Recursive specification
     - Use the smallest sufficient ``cppverify::reveal_with_fuel`` depth; after importing
       finite lemma facts, ``cppverify::hide`` an irrelevant recursive definition to keep
       the VC tractable
   * - Pointer aliasing
     - Prove distinct pointers or declare ``cppverify::aliases``
   * - Overflow / divide-by-zero
     - Add the precondition the counterexample points to (see :doc:`ch18-undefined-behavior`)
   * - Indexed access or pointer step is out of bounds (``bounds``)
     - Declare the correct ``valid(p, n)`` extent and prove the index lies in
       ``[0, n)``; a pointer without an extent addresses one object
   * - Heap fact disappears after a call
     - Give the callee a ``cppverify::modifies`` with exact cells, a range
       ``p[lo : n]``, or a region; a trusted or bodyless callee that takes a
       mutable pointer and has no ``cppverify::modifies`` forgets the whole heap
   * - Heap fact disappears after a loop
     - Add a loop ``cppverify::modifies`` naming what the loop writes, read in each
       iteration (``a[0 : i]`` for a prefix)

Further reference: :doc:`../../language/index`.