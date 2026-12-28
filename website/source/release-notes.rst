Release notes
=============

cpp-verify follows `Semantic Versioning <https://semver.org>`_. While the major
version is 0, a minor release (0.2.0) may change the contract language or the
meaning of a verdict, always with a migration path; a patch release (0.1.1)
fixes bugs and soundness issues without changing the language, and may move to
a newer point release of the same LLVM major. Moving to a new LLVM major
release changes what C++ the compiler accepts, so it takes a minor release.
``cpp-verify --version`` reports the release, the LLVM release it is built on,
and the backend versions. A build from ``main`` between releases reports the
next release with ``-dev``.

The data formats keep versions of their own, listed with each release.

0.3.0
-----

In development. Each entry says what 0.2.0 did and what happens now.

Proofs that were out of reach
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

**Bit operations on the words of a buffer.** A function that read words from
memory and combined them with ``&``, ``|``, ``^``, or a shift by a variable
was ``Unresolved [solver.timeout]`` as soon as a loop invariant or a
postcondition mentioned the result: the query was given to the solver on
bit-vectors, where it could not relate an index to an address, and on
integers the bits of a word under a quantifier stalled it. A query with such
an operation is now first tried with the operation as a function known by a
few true facts (equal operands give equal results, the result is a value of
its type, a conjunction of unsigned values is at most each of them). That
proves a loop that unites two bitsets word by word in a second, and it can
only add proofs: what it does not prove is decided as before, and
counterexamples come from the exact encoding. A fact about single bits is
stated as a lemma over plain values. The attempt takes up to a quarter of
the query's time, so a query the exact encoding settled only in the last
quarter of ``--timeout`` needs a longer one. A query on bit-vectors by
``--int-encoding=bitvector`` is not tried this way. See :doc:`language/integers` and
:doc:`book/part-ii/ch14-pointers-frames-modifies`.

**The entry state in a body.** ``cppverify::old`` was accepted only in
postconditions and loop invariants, so a lemma could not be applied to what
a buffer held before a loop rewrote it. It is now accepted in
``cppverify::check`` and in ghost code of a function body, with the same
meaning. See :doc:`language/ghost-proofs`.

**Local variables inside old.** ``cppverify::old(a[j])`` with a local ``j``
was an error (``cannot refer to local variable without a function-entry
state``), so a proof could not name what a buffer held at entry at an index
it had computed. A local now has its current value inside
``cppverify::old``, as in Dafny and Verus, while memory and parameters are
read in the entry state. An operand that only mentions locals is unchanged
by ``cppverify::old`` and draws a warning. A ``cppverify::choose`` whose
condition reads the entry state at a bound variable, which silently named
another choice before, is now an error. See :doc:`language/ghost-proofs`.

**Set comprehensions.** ``cppverify::set_of(k, body)`` and
``cppverify::set_of(k, lo, hi, body)`` are the set of the integers for which
``body`` holds, so a spec function can return the set a data structure
stands for and contracts can say what an operation does to it:
``view(s, nw) == cppverify::old(view(s, nw)).unite(view(t, nw))``. Before,
a set could only be built element by element, and a view of a buffer was a
recursive spec whose every fact needed induction. The condition of a
comprehension, and now also of a ``cppverify::choose``, gets the memory
checks of a quantifier's body: a read outside an extent in it was not
reported. See :doc:`language/expressions` and :doc:`case-studies/bitset`.

**A choice that reads memory through a spec.** A ``cppverify::choose``
whose condition read memory only through a spec function, as
``choose(k, 0, n, is_zero(a, k))``, or through another choose, was taken
for a value that no write can change: after a write to ``a`` it was still
the same choice, and a false claim about it verified. A choice now depends
on the memory its condition reads however it reads it, and so does a set
comprehension.

**Bit and word indices under a quantifier.** A fact proved for every ``k``
about ``w[k / 64]`` and ``k % 64`` was not found again for the same
statement later, because the quotient reached the solver as a case split on
signs: a postcondition identical to a ``cppverify::check`` just proved timed
out. For a quantifier's variable from a non-negative constant, a quotient
or remainder by a positive constant is now the solver's own. See
:doc:`language/integers`.

**A choice over a constexpr condition.** ``cppverify::choose(c, lo, hi,
f(x, c))`` with a ``constexpr`` function ``f`` whose body has an operation
C++ leaves undefined for some operands (a shift, a division) was
``Unresolved [construct.unsupported]``: the verifier could not check the
call's definedness. The condition is now checked for every candidate of the
range, as the body of a quantifier is. An operation written in the condition
itself, such as ``choose(c, 0, 70, (a >> c) != 0)``, was not checked at all
and is now checked the same way. See :doc:`language/expressions`.

**A bitset, bit by bit.** With the entries above, a bitset over a buffer of
words verifies with element-level specifications for ``contains``,
``insert``, ``clear``, ``unite``, and ``is_subset`` in a few seconds, and a
client that chains them. In 0.2.0 the same source was rejected for its
``cppverify::old`` in a check, and written without it, the functions that
combine a buffer read with a bit operation timed out. See
:doc:`case-studies/bitset`.

Diagnostics
~~~~~~~~~~~

**What an obligation stands for, when the solver gives up on it.** Where a
function reaches a construct the verifier cannot model, the verifier first
asks the solver whether it is reached at all. When the solver timed out on
that question, the function was ``Unresolved [solver.timeout]`` without a
word about the construct. The reason stays, since a larger ``--timeout`` may
settle the question, and the message now ends with the obligation's note,
which names the construct.

Performance
~~~~~~~~~~~

**Branches that may return.** A branch that may return leaves two ways to
reach what follows it, and the verifier wrote the condition of each way out
in front of every later statement, so a function's size doubled with every
such branch. A function of 14 lines of the form
``if (a > i) { if (b == i) return i; }`` took 20 s and 10.9 GB and was then
rejected as too large, and one of 40 lines gave no answer. Each condition
is now named once where it is formed, and what lies under it refers to the
name: the 14 lines verify in 0.5 s within 70 MB, 40 lines in 0.9 s, and 200
lines in 4 s within 110 MB. A wrong postcondition on them fails with its
counterexample in under a second. Verdicts and counterexamples are the same;
a solver reads a name as its value, so no model has to choose one for it. A
condition directly under a function's entry is not named, so a function
without nested branches lowers, and exports to Lean, as before; deeper ones
have one hypothesis ``h_path_N`` per name in their Lean goals.

0.2.0
-----

Released on 2026-11-26. Each entry says what 0.1.1 did and what happens now;
the page it links shows an example with the verifier's output, and
:doc:`migrating-to-0.2` lists what a user of 0.1.1 has to change. Archives for
Linux x86_64 and macOS arm64 are attached to the release on GitHub, as for
0.1.0; on other systems, including Windows, build from source.

**Built on** LLVM 23.1.6 (0.1.1: 23.1.3), a point release of the same LLVM
major, so the C++ the compiler accepts is unchanged. Z3 4.13.4 is built in,
as before.

Wrong results fixed
~~~~~~~~~~~~~~~~~~~

**Templates with contracts on Windows.** For Windows targets before C++20
the compiler delays parsing the body of a template, and the parser returned
before it attached the contract: a function template lost its clauses, so it
was not verified and its callers inlined it or were unresolved, and a spec
template was taken for executable code (``executable call is unsupported in
this expression context: scaled<3>``). A template with clauses, a spec or
proof template, and one whose body names ``cppverify`` is now parsed where
it is defined on every target; other templates are delayed as before, so
code that needs the delay still compiles with contracts enabled. Found by the first run of the Verify tests
on Windows.

These made 0.1.1 report ``Verified`` for a claim that is false, or compile a
program that cannot work.

**A clause takes one expression.** ``cv::post(cv::result >= 0 cv::result <= 10)``,
with its ``&&`` missing, kept the first condition and dropped the rest without
a word, so the clause checked less than it said. Anything after a clause's
expression is now an error (:doc:`language/syntax`).

**Recursion through** ``cppverify::choose``. A call inside a choose's body was not
seen as a call of the function the choose is in, so a spec that applied
itself there skipped its termination check, and its contradictory definition
let a false claim verify. The call is now checked like any other recursive
call (:doc:`book/part-ii/ch13-spec-and-proof-functions`).

**Archive replay reports proved obligations, not** ``Verified``. Replay printed
``Verified`` for every module whose obligations held, although a source
verdict also rests on facts an archive does not carry, such as a callee's
contract. It now prints ``Proved obligations: f (dependencies not checked in
replay)``, JSON status ``proved-obligations`` (:doc:`language/tooling`).

**Results that rest on Lean proofs.** With ``--lean-fallback`` and
``--lean-certify``, a spec whose termination check was sent to Lean counted
as terminating before Lean checked it. So a caller that used the spec's
definition stayed ``Verified`` when the Lean proof failed, and when another
function failed, which skipped certification. A function proved in Lean was
``Certified`` although it relied on a contract nothing establishes, such as
one without a definition. No result proved in Lean got the vacuity checks,
so a goal that held only because no execution reached it was ``Certified``
too. Certification now runs whatever else failed, before the facts verdicts
rest on are settled: a Lean result rests on the callee contracts and spec
facts its module uses, as a solver's does, and gets the same qualifiers and
vacuity checks (:doc:`book/part-ii/ch17-backends-modular-calls`).

**A spec reads exact values.** A value a spec body read through a pointer kept
its machine type, so ``p[0] + p[1]`` wrapped: a proof that the sum of
``2147483647`` and ``1`` is negative verified. Such reads are now mathematical
integers, as the rest of a spec is (:doc:`language/ghost-proofs`).

**Quantifiers in executable code are errors.** ``cv::forall`` and ``cv::exists``
outside contracts and ghost code compiled to an undefined value while the
verifier read them as quantifiers. They are now an error, as ``cv::choose``
already was (:doc:`language/expressions`).

**Spec functions in generic lambdas are errors.** A spec function called in a
generic lambda compiled, and the program failed to link. It is now reported
where it is written (:doc:`language/ghost-proofs`).

**Extent markers outside a precondition are errors.** ``valid(p, n)`` declares
an extent only as a top-level condition of a precondition. Anywhere else it
meant ``true``, so ``cv::post(valid(cv::result, 4))`` verified for a function
that returns ``nullptr``. In a postcondition, a loop invariant, a
``cppverify::check``, ghost code, or a spec function it is now an error for
that function (:doc:`language/pointers`).

**Contracts must be defined.** A contract is C++, evaluated where the function
is called and where it returns, but 0.1.1 never checked that it was defined
there: a precondition was only assumed, and the reads of a postcondition, a
loop invariant, or a ``cppverify::check`` were not checked against extents. The
logic defines what C++ does not, so a trusted ``cv::post(1000 / cv::result >
0)`` excluded a result of 0, and a caller that divided by that result
verified. Each clause is now checked where it is evaluated: preconditions in
order, each where the ones before it hold; postconditions in the state the
function returns in, or for a trusted function or one without a definition in
every state its frame allows; and every clause with the memory checks of the
body. A clause that may be undefined fails as ``contract of f``, and callers
that rely on it are ``Unresolved`` with reason ``callee.contract``. A contract
that tests a condition after using it, as ``cv::pre(a / b > 0 && b != 0)``
does, needs the test first (:doc:`language/functions-loops`).

**Clang's own analyses.** ``noexcept`` of a contract expression crashed or hung
the compiler, as did a contract expression in a C++98 constant; the static
analyzer reported nothing after a ghost block; libclang hid the constructs;
and a contract expression in a template's signature produced a malformed
symbol. Each now behaves by the construct's meaning (:doc:`language/tooling`).

**Lean certification against proofs in bad faith.** Certification compiled
``Check.lean``, which imports the user's modules, and read the text that its
``example : G := G_proof`` and ``#print axioms`` printed. So a few macros in
``User.lean`` that rewrote those two commands certified proofs of ``True`` for
a false postcondition, and so did a theorem of the goal added by a command
with ``debug.skipKernelTC`` and checked by no kernel, in the proof file or in a
module it imports. Certification now checks the compiled modules with a
program that elaborates none of the user's source: the kernel replays every
module of the project a proof imports, into one environment with the
toolchain's modules imported once, the proof's type must be exactly its goal, and its axioms are collected from the constants it uses. A failing
proof also no longer fails every function of the project: each function is
certified on its own goals (:doc:`book/part-ii/ch17-backends-modular-calls`).

**Lean goals keep their grouping.** The Lean export placed parentheses by a
precedence table of its own, not Lean's, so ``(a ^ b) + 1`` became
``a_0 ^^^ b_0 + 1``, which Lean reads as ``a ^^^ (b + 1)``. With
``r = (a ^ b) + 1`` and ``s = a ^ (b + 1)``, a Lean proof certified the false
``cppverify::check(r == s)``. A term of numerals alone was read in Lean's
``Nat``, so a proof certified ``cppverify::check(2 - 3 == 0)`` too, ``2 - 3``
being 0 there. Machine division by zero meant Lean's 0, not the value the
solvers and the counterexample checker give. Every operator now keeps its
grouping under Lean's precedence, every numeral has its type
(``(3 : Int)``), and division by zero is SMT-LIB's (``BitVec.smtUDiv``,
``BitVec.smtSDiv``)
(:doc:`book/part-ii/ch17-backends-modular-calls`).

Failures that were not real
~~~~~~~~~~~~~~~~~~~~~~~~~~~

These made 0.1.1 report a failure, or reject a function, for C++ that is
correct.

**Loops that never repeat.** A loop whose condition is the constant false, as in
``do { ... } while (0)`` macros, forgot the state it changed, and the code
after it could fail for values it never produces. Its state now carries over
(:doc:`language/functions-loops`).

**Class invariants in loops.** A loop that called member functions of an
object, outside its class, forgot the object's class invariant: at the loop
the verifier knew only what the loop's invariants said, so the next call
failed its ``[type-invariant]`` check, and an invariant over private fields
could not be restated there. A loop now keeps the class invariant of every
object it reaches, the local objects alive at it and those its function's
reference and pointer parameters address, checked at entry and kept by
every iteration like the user's own; a loop in a member function of the
class keeps none of its class's (:doc:`language/structs`).

**Loops that initialize local storage.** Every iteration of a loop after the
first saw the local storage the earlier ones wrote as uninitialized, so a
loop filling a local array failed its ``initialization`` check, at the
invariant that stated what it had written or at a read after the loop. What
was initialized before a loop now stays initialized, and an invariant holds
at the head of each iteration with its definedness, which shows the elements
it reads initialized and in bounds (:doc:`language/functions-loops`).

**Loops that write local storage.** A loop that wrote a local array, a local
record, a ``new`` object, or a local through a reference forgot the value of
every object, so a claim about a local the loop never touches failed after
it. Such a loop now writes only the objects it stores to, as a loop over
parameters always did (:doc:`language/functions-loops`).

**Calls that write a record.** A call whose footprint is a record
parameter's object, as a member function's default ``modifies(*this)`` is,
framed its bytes with a quantified relation, and a claim the call
falsifies often ended ``solver.timeout`` instead of a counterexample. The
object is now its leaves, each one cell, and such a claim fails in a few
seconds (:doc:`language/structs`).

**Null minus null.** The difference of two null pointers failed its
``pointer-difference`` check; it is 0, as C++ defines (:doc:`language/pointers`).

**C++20 shifts.** A signed left shift followed the C++17 rule in every mode, so
``-1 << 1`` failed under ``-std=c++20``. From C++20 it is the value C++20
defines (:doc:`language/integers`).

**Enumeration ranges.** A value of an enumeration without a fixed underlying
type could take values outside its range, so true claims failed with values
such as ``c = 4294967295``. Every such value is now assumed to be in the
range C++ gives it (:doc:`language/integers`).

**Values read through** ``new`` **pointers.** ``*p + 1`` on a pointer from ``new``
was rejected as arithmetic on the pointer; values read through such a
pointer are now ordinary integers (:doc:`language/dynamic-storage`).

**Out-parameters.** Passing storage that is not initialized yet to a function
that writes it (``int a; init(a);``) was a failure, or stopped the file. A
reference or pointer parameter whose storage the body writes before it reads
it is now an out-parameter: callers may pass storage not yet initialized,
the function's reads of it are checked against what it wrote, and the parts
it writes on every path, and those its postconditions read, are initialized
after a call. A call that passes such storage to a parameter the callee may
read first is ``Unresolved`` with reason ``construct.unsupported``
(:doc:`language/pointers`). A constructor that calls a member function
writing its object no longer fails its frame check.

**One condition, one choice.** Every ``cv::choose`` was a choice of its own, so
``cv::choose(k, k > n) == cv::choose(k, k > n)`` failed with a counterexample,
and so did a choice over memory compared across a write to another object.
Chooses whose conditions are written alike are now one choice, a choice
keeps its value across a write that leaves what its condition reads as it
was, and a counterexample may give one choice two values only where
something it reads differs (:doc:`book/part-ii/ch13-spec-and-proof-functions`).

**Choices in counterexamples.** A counterexample could use a value of
``cv::choose`` that its body excludes, so true claims about a choice failed.
Every choice a counterexample uses is now checked against its body
(:doc:`book/part-ii/ch13-spec-and-proof-functions`).

**Reads clauses over a choice.** A spec whose body applies ``cv::choose`` to
memory failed its ``cppverify::reads`` check (``calls choose, which reads the
heap without a reads clause``), although its frame held every cell the choice
reads. The check now follows the loads of the choice's body, and the facts a
spec's checks assume, its induction hypothesis included, reach the
applications inside a choice too (:doc:`language/ghost-proofs`).

**Vacuity findings of downgraded results.** A result that is ``Unresolved``
because a fact it relies on is not established could still be marked
``[vacuous]``, from that very fact, and whether it was depended on the
solver's search. Such findings are now dropped
(:doc:`book/part-ii/ch16-when-verification-fails`).

**Callers of functions proved in Lean.** With ``--lean-fallback``, a function
proved by Lean, or by Z3 and Lean together (``Proved (z3+lean)``), did not
establish its contract, so the callers Z3 proved were ``Unresolved`` with
reason ``callee.contract``. Its contract now holds for them as a verified
function's does (:doc:`book/part-ii/ch17-backends-modular-calls`).

**Slices passed through a copy.** A function that requires ``valid(p, n)``
accepted an argument only when it was written as a parameter plus an offset,
as in ``first(a + 1, 3)``. Other arguments failed with a counterexample, even
when the program was correct:

- a copy of such a pointer (``const int *q = a + 1; first(q, 3);``);
- a choice between pointers (``c ? a + 1 : b``);
- a pointer stepped in a loop;
- a result whose contract says where it points.

Such an argument is now accepted when its elements lie in one of the caller's
objects (:doc:`language/pointers`).

**Callee frames inside the caller's.** A call could fail its ``frame`` check
although the callee writes only cells the caller may write, in two cases:

- a callee that writes its one object (``modifies(*p)``) passed a cell the
  caller may write, as in ``set(a + 2, 5)`` under ``modifies(a[2])``;
- a pointer copied into an object the caller may write, as in
  ``int *q = a + 2; set(q, 5);`` under ``modifies(*a)``.

The callee's footprint is now compared with the caller's frame cell by cell
(:doc:`language/pointers`).

**An empty extent inside another object.** Two address parameters of which
one has a ``valid`` extent are disjoint over their extents, which allows an
empty extent anywhere; the check of the pair over one object each was made as
well, so ``touch(b, &b->len, 0)``, an empty extent into ``*b``, failed its
``aliasing`` check. Only the extents are compared now (:doc:`language/pointers`).

**A record member named whole in** ``cppverify::modifies``.
``cppverify::modifies(p->left)``, for a member that is a record or an array,
was taken for one cell holding the whole member. A call ``reset(&p->left)``
of a function that may write its object failed its ``frame`` check, and a
call of the function itself could not be verified (``obligation lowering
failed: ... (invalid sort in obligation IR)``). The footprint is now the
bytes of the member (:doc:`language/structs`).

**Lean goals that could not be proved.** In a Lean goal a quantifier took
everything after it into its body, which made a goal with a quantified fact
before its conclusion say more than its obligation: the goal of a call that
must establish ``cv::pre(cv::forall(k, 0, n, k >= 0) && n < 8)`` had no
proof. A signed right shift of a signed right shift lost its parentheses, and
a spec applied under a quantifier, as in
``cv::forall(k, 0, n, total(k) >= 0)``, had its definition stated with ``k``
outside the quantifier: neither project built. ``decide`` could not evaluate
a machine comparison such as ``cppBvSlt``. Quantifiers are now closed before
what follows them, every operator keeps its grouping, a definition under a
quantifier is stated for every value of its variable, and ``decide``
evaluates the machine comparisons at constants
(:doc:`book/part-ii/ch17-backends-modular-calls`).

C++ that compiles now
~~~~~~~~~~~~~~~~~~~~~

**Contracts in templates.** A template whose contract depends on its
parameters did not compile. Its contracts now compile and are instantiated
with it (Templates, below), and a template without contracts no longer stops
the file (:doc:`language/functions-loops`).

**Apple's assertion macros.** On Apple targets ``<AssertMacros.h>`` defines a
``check(assertion)`` macro, which turned every ``cppverify::check(...)`` after
it into ``error: expected unqualified-id``. ``-fverify-contracts`` now defines
``__ASSERT_MACROS_DEFINE_VERSIONS_WITHOUT_UNDERSCORES`` to ``0`` on Apple
targets unless the command line defines it, so the header defines only its
``__Check``, ``__Require``, and ``__Verify`` names (:doc:`language/syntax`).

**Headers shared with other compilers.** Contracted code compiled only with
this Clang and ``-fverify-contracts``, and nothing told a header which
compiler read it, so a project that GCC, MSVC, or upstream Clang also builds
could not keep its contracts in its sources. ``-fverify-contracts`` now
predefines ``__cppverify__``, with the release in ``__cppverify_major__``,
``__cppverify_minor__``, ``__cppverify_patchlevel__``, and
``__cppverify_version__``, and a macro that is empty without it keeps each
construct out of every other compiler's way. A failure inside a macro's
argument is located where the argument is written, as Clang shows its own
errors, in the JSON record, the obligation's ID, and the counterexample's
notes too; before, those named the macro's use (:doc:`language/syntax`).

**Records through pointers.** Through a pointer, 0.1.1 reached only a record's
direct fields (``p->x``). A nested field (``p->inner.y``), a field of an
element (``p[k].x``), and an element of an array member (``r->buf[i]``) were
errors, so a ring buffer, a fixed-capacity stack, or any record that holds its
storage inline could not be verified. Each of them is now a heap cell, at any
depth: code can read and write it, contracts and ``cppverify::modifies`` can
name it, and a reference can bind to it. Each index is checked against its own
array, so ``r->buf[8]``, which has the address of the next field, is still an
error (:doc:`language/structs`).

**Pointers into records.** A pointer into the object a pointer addresses was an
error: a member array passed to a buffer function (``first(r->buf, 8)``), a
pointer walking it (``for (const int *q = r->buf; q != r->buf + 8; ++q)``),
and the address of an element, a field, or a nested record (``&r->buf[i]``,
``&r->head``, ``&r->inner``). The address of an element of a parameter's own
buffer (``&a[2]``) was an error too. These are supported now. A pointer into
a record may address only the array, field, or record it points into:
accesses, steps, pointer differences, and call arguments through it are
checked against that subobject, so ``q[8]`` past ``r->buf`` is an error,
though it lies in ``*r``. One formed in an operand that ``&&``, ``||``, or
``?:`` evaluates only on its own path is checked only there, so ``i < 8 &&
&r->buf[i] == q`` needs nothing of ``i`` when ``i >= 8``
(:doc:`language/structs`).

**Records through references.** A reference to a record (``Counter &c``,
``const Counter &c``), as a parameter or a local, was an error
(``unsupported C++ type in verification: Counter &``), so the free function
form of a method on an object, ``bump(Counter &c)``, could not be verified.
A reference to a record is now a pointer to it that is never null and never
reseated: ``c.n`` and ``c.buf[i]`` are cells of the object, ``&c.n`` and
``c.buf`` point into it, ``cppverify::modifies(c)`` is the whole object, and
a reference can be bound to ``*p``, ``p->left``, ``a[i]``, or another
reference (:doc:`language/structs`).

**Member functions.** Contracts on a member function written in its class
were ignored with a warning, and one defined outside its class was an error
(``member function verification is unsupported``). A member function of a
class without bases or virtual functions is verified now, as a function of
``this``: fields are cells of the object, ``c.bump()`` passes ``&c``, its
clauses may name members declared after them (the complete-class context of
C++26 contracts), and a non-const one without ``cppverify::modifies`` may
write its object. Virtual functions, destructors, and conversion functions
are errors naming the function (:doc:`language/structs`).

**Constructors.** A constructor was an error (``constructors are not
verified yet``), and a class with one was not a supported type, so a local
of it could not be declared. A constructor of a trivially copyable class
without bases is verified now: its object is the caller's storage, every
member uninitialized at entry, its member initializers run in declaration
order with in-class initializers for the members it does not name, and it
must initialize every member by its end. ``Counter c(5);`` passes ``&c`` and
leaves an initialized object; an implicit or defaulted default constructor
runs its members' initializers in place (:doc:`language/structs`).

**Class invariants.** A ``cppverify::type_invariant`` held only for records
passed and returned by value; member functions and constructors ignored it.
On a class now, every public member function assumes it on entry and must
restore it, every constructor must establish it, and it is checked at every
call, internal ones included; an extent of a pointer field in it is assumed
on entry. An object passed by reference or pointer satisfies it on entry and,
when mutable, at exit, where before only a record passed by value did
(:doc:`language/structs`).

**Templates.** The contracts of templates were ignored with a warning, so
no specialization was verified, and a call to one from verified code was an
error. Each specialization a translation unit instantiates is now verified
as a function of its own, named with its arguments (``twice<int>``,
``Box<int>::get``), with its contract instantiated as its body is, loop
contracts, assertions, and ghost code included, and a class template's type
invariants with the class; a diagnostic about it notes where it is
instantiated, and a contracted template, or member of a class template,
that nothing instantiates is reported. ``cv::post(cv::result > 0)`` and ``cv::old(x) > 0``
of a template's type did not compile (``invalid operands to binary
expression ('T' and 'int')``) (:doc:`language/functions-loops`).

**The address of a local in a contract.** ``size(&r)`` in a loop invariant
or a ``cv::check``, for a local object ``r``, was an error (``raw address-of
is unsupported until lexical lifetime and escape effects are modeled``).
A contract may now take the address of a local object in memory, since a
spec it is passed to cannot keep it; in ghost code, which could, it is
still an error (:doc:`language/structs`).

**Hiding a spec template's specialization.** ``cv::hide(at<4>)`` and
``cv::reveal_with_fuel(steps<2>, 4)`` stopped the function (``unsupported C++
type in verification: <overloaded function type>``). They now name that
specialization, and a template's name alone is an error, as in C++
(``reference to overloaded function could not be resolved``)
(:doc:`language/ghost-proofs`).

**A ring buffer case study.** A class template ``Ring<N>`` with private
fields and a class invariant, specified as a FIFO queue through spec views,
with clients that use a range-based ``for``, a ``switch``, and an object
passed by reference: six functions verify in about 2 s, and the classic
wraparound bug fails with the store that breaks the invariant
(:doc:`case-studies/ring-buffer`).

**std::min and std::max.** In a contract they ended ``Unresolved:
obligation lowering failed: f (missing spec definition: fn_...)``, as did
any function using a ``constexpr`` helper that could not be lifted. Of two
integers they now mean what the standard says, whatever the library, in
contracts and in code; any other function of the standard library is an
error naming it, a helper that cannot be lifted is named in the verdicts
that rely on it, and a lifted helper's references to ``const`` integers
stand for their values (:doc:`language/functions-loops`).

**Member operators.** For a member ``operator==``, ``a == b`` passed ``a``
for the operator's parameter and ``b`` as an argument beyond it, an error,
and an operator returning ``*this`` by reference (``Money &operator+=``) was
an unsupported type. A member operator now takes its first operand as its
object, and one returning its own object is verified as returning nothing. A
callee with local objects of its own can now also be lent the caller's local
objects (:doc:`language/structs`).

**Records in memory by value.** A record kept in memory, a local object or
one a pointer or reference addresses, could not be passed, returned, or
(through a pointer) copied by value (``aggregate value use of an automatic
object is unsupported``, ``unsupported aggregate field base expression``).
Such a value is now its fields, each read where it is, with the bounds,
validity, and initialization checks of that read (:doc:`language/structs`).

**Extents of pointer fields.** ``cv::valid(s->data, s->len)`` was an error
(``valid marker requires a bare complete-object pointer and an integer element
count``), so a record that describes a buffer by a pointer and a length (a
string view, a span) could not be verified. A pointer field of the object a
pointer or reference parameter addresses now takes an extent as a pointer
parameter does: accesses through it are checked against the extent, a call
checks the extent at its arguments, and the buffer is disjoint from the other
parameters' objects by default (:doc:`language/structs`).

**Local objects passed to callees.** A local record passed to a reference
parameter (``bump(c)``), and the address of any local passed to a pointer
parameter (``reset(&c)``, ``inc(&x)``, ``inc(&c.n)``), were
``construct.unsupported`` or errors (``raw address-of is unsupported until
lexical lifetime and escape effects are modeled``). They are verified now
when the callee keeps no address of the local, which the call checks: it
stores none in memory, returns none, frees none, and passes one only to
callees that keep none. The callee writes only its footprints in the local,
and every field of a record must be initialized, since the callee reads it as
initialized (:doc:`language/structs`).

**Calls in expressions.** A call was supported only as a statement or a whole
initializer, assignment, return value, or argument; ``return inc(x) * 2;``,
``if (try_get(out, ok))``, ``while (next(i) < n)``, and ``sq(a) + sq(b)``
stopped the file with ``executable call is unsupported in this expression
context``. A call of a function whose result is a scalar or a pointer may now
stand anywhere in an expression or condition, and runs where C++ evaluates
it: a ``&&``, ``||``, or ``?:`` operand's call only on its path, a loop
condition's at every test. Where C++ leaves the order of operands open, a call
that may write what another operand reads is an error at the expression,
and an assignment's right operand is evaluated before its target, as C++17
says (:doc:`language/functions-loops`).

**Range-based for loops.** ``for (int v : a)`` stopped its function
(``unsupported statement: CXXForRangeStmt``). A range-based ``for`` loop over
an array (a local array, an array member, a constant table) is now verified,
its variable a copy of each element or a reference to it, and its contract
names the position with the new construct ``cppverify::index``; without a
measure it decreases the elements left (:doc:`language/functions-loops`).

**Lookup tables.** A read of a global or ``static`` array, or of a string
literal, was an error (``the global array 'table' is unsupported``), which
ruled out the tables at the heart of CRC, base64, and UTF-8 code. An element
of a constant table, a ``const`` or ``constexpr`` array with a constant
initializer or a string literal, is now the value its initializer gives it,
and each index must lie in its array (:doc:`language/pointers`).

**Global records and arrays.** Only integral globals were supported; a
record or array global was an error (``global aggregate access is
unsupported``, ``the global array 'table' is unsupported``). A mutable global
of a record or array type is now an object at a fixed address of its own:
its fields and elements are cells, each index bounded by its array, written
only within ``cppverify::modifies`` (the whole object, a field, an element, or a
range such as ``history[0 : 8]``), and a pointer into it is bounded by the
array, field, or record it is formed from, so it may be passed as a slice
(:doc:`language/pointers`).

**Static locals.** A static local that was not a constant table was an
error (``static local variables are unsupported``). One with a constant
initializer is now its function's own state: any value at entry, written
without a frame, and changed by a call exactly when the callee may reach its
function, directly or through other calls. An initializer that runs code at
the first call, and a pointer to or into a static local, are errors
(:doc:`language/pointers`).

**assert and calls that do not return.** ``assert(c)`` stopped its function
(``unsupported statement: ParenExpr``), and a call to ``abort`` or ``exit``
was an error (``call to function without a verification contract``).
Reaching a failed ``assert`` or a call that does not return is now a failure
of the new kind ``unreachable``, and after ``assert(c)``, ``c`` holds; with
``NDEBUG`` an ``assert`` is nothing. An uncontracted ``constexpr`` helper's
``assert`` is checked at each call. ``[[assume(e)]]`` and
``__builtin_assume(e)`` are proved, then assumed. A statement that only
computes a value is computed, with its checks (``x + 1;`` was ``unsupported
expression statement``). LLVM's ``alignTo``, ``maxUIntN``, and
``SignExtend64`` verify with their asserts (:doc:`language/functions-loops`).

**Small forms of everyday C++.** Each of these stopped its function:
character literals (``'0'``, ``L'A'``), a ``consteval`` call and an ``if
constexpr`` condition, a template value parameter used as a value, a default
argument, ``static_assert``, a local ``typedef`` or ``using``, a local class
or enumeration, ``__builtin_expect``, ``return Pt{a, b};``, and ``auto [a, b]
= p;``. Each is now what C++ makes it: a literal or a constant its value, a
default argument evaluated at the call, a declaration nothing at run time,
``__builtin_expect(e, c)`` the value of ``e``, an initializer list the fields
in order, and a structured binding a copy whose fields the bindings name
(:doc:`language/integers`, :doc:`language/structs`,
:doc:`language/functions-loops`).

**Expressions that evaluate nothing at run time.** ``noexcept(e)``, a
requires-expression, a concept, a type trait such as ``__is_same(T, U)``,
``offsetof``, and ``__builtin_LINE()`` stopped their function
(``unsupported expression: CXXNoexceptExpr``). Each is now the value Clang
computes for it (:doc:`language/functions-loops`).

**Pointer steps and reused names.** ``++p``, ``p--``, ``p += n``, and
``p -= n`` on a pointer were errors (``pointer increment/decrement is
unsupported``, ``pointer compound assignment is unsupported``), and so was a
local that took the name of a parameter or of another local, even in a later
block, as two ``for (int i = ...)`` loops in one function do (``local variable
shadowing is unsupported``). A pointer step as a statement is now the
assignment it abbreviates, with the checks of that step, and each declaration
is a variable of its own (:doc:`language/pointers`,
:doc:`language/functions-loops`).

**Switch statements and loop forms.** ``switch`` stopped its function with
``unsupported statement: SwitchStmt``, and so did ``break`` and ``continue``
in a ``do`` loop, a condition declaration (``while (int k = next(i))``), a
``for`` loop without a condition, and a comma expression as a statement (the
increment ``i++, j += 2``). All of them are verified now, with C++'s meaning:
a switch runs from the matching label, or from ``default``, to a ``break`` or
its end, falling through labels, with an init statement, a condition
variable, GNU case ranges, and nested loops and switches; a ``break`` in a
``do`` loop's first iteration skips the loop and a ``continue`` goes to its
condition. Specs and lifted ``constexpr`` helpers may switch too. A label
inside another statement of its switch (Duff's device) is an error at the
statement (:doc:`language/functions-loops`).

Running cpp-verify
~~~~~~~~~~~~~~~~~~

**A confirmation by proof keeps to its time.** When a counterexample's
check runs out of time, the verifier tries to confirm the counterexample by
a proof at that input, within five seconds by default. Before the proof it
computed every spec application with constant arguments and gave the solver
one equation per step, up to 20,000. Z3 cannot be stopped while it takes in
such facts, so the five seconds could become minutes: with
``--certify-timeout=50``, 19 of 59 runs of the suite's
``spec_automation.cpp`` took 135 to 180 s, and a slow build of the verifier
did not finish in 900 s. A confirmation and an automatic induction now get
at most 200 such equations, the limit their later rounds already had; the
same runs take 6 to 16 s with the same verdicts. A confirmation that needed
more computed steps than that now leaves its verdict unresolved; a lemma
about the spec settles it. ``--dump-smt2`` scripts say which queries these
are (:doc:`language/tooling`).

**Proved functions are not verified again.** The proof cache kept proofs of
single obligations, and looked them up after lowering a function, which for
many functions is most of the time: a second run of the suite's
``safe_fib.cpp`` took 5.4 s of the first run's 5.8 s. With the Z3 backend,
``--proof-cache`` (``-fverify-cache``) now also records each function all of
whose verdicts are proofs, under a key of everything its verification read:
the function, the contracts of the functions it calls, the specs it applies
with their bodies, the records it uses, the options that change what is
proved, and the build of the verifier and of Z3. A run that makes the same
key reads the record before it lowers anything: the second run takes 0.05 s.
Moving code, comments, and edits to other functions leave a record valid; an
edit to a callee's body verifies the callee again and not its callers. What
each verdict rests on is still settled in every run, so a recorded proof is
demoted when a contract it assumes fails. A verdict unresolved for want of
time is recorded as well, with its limits, its number of workers, and where
the function is: a run with no larger limit, no more workers, and nothing
moved reads it in place of waiting the limit out again, and says so in a
note. Failures and other unresolved verdicts are verified every run.
``--proof-cache-check`` verifies all the same, reports a record of a proof
that differs, and replaces the record of a timeout with what it finds. The
summary counts the replayed functions the run reports. See *Functions the
proof cache replays* in the tooling reference.

**Source lookups from parallel failures.** With more than one job, a failure
whose counterexample passes through a loop gets notes from unrolling the
loop, and those looked up source lines without the lock that the other
lookups take, while other functions looked up theirs; so did a failure's
place when its source was not recorded. The source manager caches its last
lookup, so this was a data race on that cache, which ThreadSanitizer found
and which could misplace a note or a check. Every lookup made while functions
are verified at once now takes the lock.

**Induction for lemmas that time out.** The automatic inductions ran only
when unfolding a recursive spec could not settle a claim, so a lemma such as
"an order on adjacent elements is an order on all of them" ended
``solver.timeout``. A lemma the solver cannot settle within its timeout is
now tried by induction too, including strong induction on a variable that
indexes memory (``[by induction on j]``); an executable function is not
(:doc:`book/part-ii/ch13-spec-and-proof-functions`).

**Paths that the facts about specs close.** The vacuity checks asked whether
anything reaches a verified function's end, so an assumption that removed
only some paths went unnoticed: the contradictory definition of a spec
recursive through ``cppverify::choose`` made one argument impossible and its
function verified without a mark. The facts the verifier adds about specs
are proved before use, so one that is wrong is a bug in the verifier; now,
for every verified function that applies a spec, the first branch,
``return``, loop body, or loop exit that those facts close but the code alone
reaches gets a warning, which says that the code is dead or a fact is wrong.
A ``cppverify::check`` of the fact before it keeps a dead branch on purpose
(:doc:`book/part-ii/ch16-when-verification-fails`).

**Verification in a build.** ``clang++ -fverify-contracts`` verified every
file with the defaults (Z3, 30 seconds a query, one job), and each file
without contracts warned ``no verifiable functions found``, so a build that
gave the flag to every file printed a warning for most of them. A compilation
now takes ``-fverify-backend=``, ``-fverify-timeout=``, ``-fverify-jobs=``,
``-fverify-cache=`` (proofs shared by every compilation that names the
directory), and ``-fverify-report`` (the results as JSON Lines beside each
object, or ``-fverify-report=<file>``); a file without a function to verify
says nothing, and the reference shows a CMake recipe, with ``-fno-verify``
for fast development builds (:doc:`language/tooling`).

**Verification before code generation.** ``clang++ -fverify-contracts``
verified on a thread of its own while it generated code from the same AST,
and code generation fills caches of the AST and of the source manager that
the verifier reads: a ThreadSanitizer build of Clang reported races on type
sizes, linkage, and source lines in 4 of 4 compilations of a file with
contracts and templates. A compilation now verifies first, and a failure
stops it before any code is generated.

**Results as records, SARIF, and annotations.** JSON records had no source
for a verified function, a failure's range began at its caret and ended at
the first column of its last token, compiler errors stayed text, and nothing
ended the run; there was no SARIF. JSON records are now
``cppverify.diagnostic/2``: every one names its function and where it is
declared, a failure spans its whole expression to the column after its last
character and gives its counterexample and path as the text prints them, the
compiler's own errors and warnings are records with their notes, and a
``cppverify.summary/1`` record ends the run. ``--diagnostics-format=sarif``
writes one SARIF 2.1.0 log for code scanning, each failure with its path as
a code flow, and ``--diagnostics-format=github`` annotates errors and
warnings in a GitHub workflow (:doc:`language/tooling`).

**Failures read like compiler errors.** A failure was one line that named its
obligation by an internal identity and listed every SSA version of every
variable with its type (``verification failed: abs
[fn_5f5a3361627369::overflow@5:3] (counterexample: x [ssa=x_0] [type=i32] =
-2147483648; trace: return.return@5:3 value=-2147483648)``). It is now a Clang
error at the failing source, with the line and a caret under the check, the
kind of check in brackets, the counterexample as a note in source names (each
variable once with the values it takes along the path joined by ``->``, a
hidden local told apart by its line, a reference as ``&r``), and each step of
the path as a note at its line, in the static analyzer's words (``takes the
true branch``, ``calls f(3)``, ``returns -2147483648``); a long path shows its
first and last five steps. The values no longer include those of branches the
path does not take, which the old list gave as if they were values of the
execution, and a check that fails at a store, a ``delete``, or a ``return`` no
longer lists that operation as a step taken (in JSON as well). A ``clang++ -fverify-contracts`` compilation reports each result as a
diagnostic of its own instead of printing the verifier's text and then one
``verification failed`` error: a failure or an unresolved result is an error,
a warning belongs to ``-Wcppverify`` (so ``-Wno-cppverify`` and
``-Werror=cppverify`` work), a proof is a remark shown with ``-Rcppverify``,
and ``-fdiagnostics-format=sarif`` carries them all. In JSON Lines a record's
``message`` is the new error text (:doc:`language/tooling`).

**Failures at the part that fails.** A failure pointed at its whole clause
(the top-level ``&&`` of ``cv::post(0 <= cv::result && cv::result <= 50)``),
at the start of the statement for an operation that overflows or for a call
whose precondition does not hold (``int y = x * x + 1;`` at ``int``), and
never showed which of the callee's clauses fails. It now points at the part
the counterexample makes false: a clause's first false conjunct, the
operation itself (``x * x``) under the conditions around it, and the call
(``half(2 * y + 1)``), with a note at the callee's clause, its conjunct that
does not hold (``x % 2 == 0``); JSON gives that clause as ``related``, SARIF
as a related location. A call's step on the path is at the call too. The
check's ID keeps its anchor (:doc:`language/tooling`).

**Bit builtins.** A call of ``__builtin_clz``, ``__builtin_ctz``,
``__builtin_popcount``, ``__builtin_parity``, ``__builtin_ffs`` (each with
its ``l`` and ``ll`` forms), or ``__builtin_bswap16/32/64`` stopped its
function (``call to function without a verification contract``). Each is now
its exact definition over the operand's bits, and ``__builtin_clz`` and
``__builtin_ctz`` of 0, which GCC leaves undefined, fail a check of the new
kind ``builtin-argument`` at the call. A ``static_assert`` with a message in a
function crashed cpp-verify; it now does nothing, as one without a message
did (:doc:`language/functions-loops`).

**Writes in expressions.** The value of an increment, a decrement, an
assignment, or a comma expression inside a larger expression (``a[i++]``,
``*dst++ = *src++``, ``while (k-- > 0)``, ``if ((c = *p) != 0)``,
``a = b = 0``) stopped its function (``unsupported unary operator``,
``unsupported binary operator``). Each write now runs where C++ evaluates it,
a ``&&``, ``||``, or ``?:`` operand's only on its path, and its value is read
there, a postfix operator's before the write. An expression the verifier
reads twice, as a compound assignment's target, is still evaluated once.
Where C++ leaves the order of operands open, a write that another operand may
read is an error at the expression, as such a call already was
(:doc:`language/functions-loops`).

**Functions without contracts.** A call of a function without a contract
stopped its caller (``call to function without a verification contract``),
so every small helper needed a contract before its callers could be
verified. A call of one with a body now runs that body: the verifier inlines
it, so the caller's proof covers it at the arguments the caller passes, its
checks are the caller's, and a failure in it is shown at its operation in the
caller's verdict, with its variables named ``helper::x``. Helpers may hold
loops with their invariants, early returns, and calls of other functions,
and member functions are helpers too. Such a function is verified where
verified code calls it, and on its own only when none does. Recursion, a
record returned by value, allocation, ``cppverify::old`` in a loop invariant,
and more than 2000 inlined statements in one function each need a contract,
and say so (:doc:`language/functions-loops`).

**The C library's memory functions.** A call of ``memcpy``, ``memmove``,
``memset``, ``memcmp``, or ``abs`` stopped its function (``call to function
without a verification contract``). Over arrays of integers, enumerations,
or ``bool``, the memory functions are now calls of their models, contracted
declarations in ``<cppverify.h>`` for each type of object, trusted like the
library itself, so a proof that uses one shows it (``[trusts=memcpy]``); a
copy whose ranges overlap fails its ``aliasing`` check. ``abs`` is its
definition, with an ``overflow`` check at the minimum. Records, pointers, and
the string functions are not modeled yet (:doc:`language/pointers`).

**cvc5's counterexamples.** A failure cvc5 found (``--backend=cvc5``, or a race
cvc5 won) gave no values and no path: the certifier checked its model and the
verifier then dropped it, so the JSON record had no ``model`` or ``trace``,
and under ``--lean-fallback`` a race cvc5 won wrote no Lean refutation (``the
solver's model gives the goal's variables no values``). It now shows the
counterexample and the steps of its path exactly as a failure Z3 finds does,
in text, JSON, SARIF, GitHub annotations, and archive replay, evaluated by the
certifier in the checked model; the race's refutation states its values
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**Queries as SMT-LIB scripts.** The only view of a query was
``--dump-ir=4``, Z3 terms without declarations or a check, which no solver
reads. ``--dump-smt2=DIR`` writes every query cpp-verify sends to Z3 or cvc5
as a script that ``z3 FILE`` or ``cvc5 FILE`` runs on its own: the options
cpp-verify gave the solver, as commands, the query, its check, and the
answer cpp-verify got, in a file named by the function and the obligation,
for solver bug reports and for comparing solver versions
(:doc:`language/tooling`).

**Counterexamples after a loop.** A failure whose counterexample passed
through a loop looked like any other, though its state there came from the
loop's invariants and no execution need reach it: the first loop most users
write, without an invariant, failed with ``c = 0`` after ``while (c < n)``.
Such a failure now says so in a note, and unrolling each loop then looks for
an execution that fails the same check within ``--confirm-bound`` iterations
(default 10): it gives that execution, or says that no execution fails the
check (when unrolling proves it) or that none fails it within the bound. The
execution it gives passes the failing checks before this one, and a check
that holds in every execution that passes them is noted with an earlier
check that fails. A failure of a function whose loop has no
``cppverify::decreases`` names that loop too
(:doc:`language/functions-loops`). The search takes at most a sixth of the
query timeout (5 s by default), and when its time ends before the bound the
note says how many iterations it settled (:doc:`language/tooling`).

**Contracts across files.** A contract declared in a header and defined in
another file left every caller ``Unresolved [callee.contract]``, even when
one run verified both files, and the warning's advice,
``[[cppverify::trusted]]`` on the declaration, also stopped the verification
of the definition, which inherited the mark, so a wrong body was never
checked. Now one run over several files settles such a contract: a proof
that rests on it stands once the verification of its definition in another
file establishes it, and is ``Unresolved`` with ``callee.contract``
otherwise, naming the file. Files verified apart, as a build verifies each
object, record their contracts (``clang++ -fverify-contracts-out=FILE``,
``cpp-verify --contracts-out=FILE``), and ``cpp-verify --check-contracts``
settles the records the same way, failing for each proof whose assumed
contract is not established. A definition is trusted only by a mark of its
own, so a trusted header declaration no longer hides it
(:doc:`language/functions-loops`).

**Every failure of a function.** A function reported only its first failing
check. ``--max-failures=N`` reports the first ``N`` (``0``: every one), each
with its own counterexample and notes; a check after a failure is reported
only when an execution that passes the earlier failing checks fails it, as
Dafny reports every failing assertion (:doc:`language/tooling`).

**A summary, and what to print.** A run now ends with one line that counts
its verdicts by kind, with the reasons of the unresolved ones and the time it
took (``Summary: 12 verified, 1 failed, 2 unresolved (spec.fuel 1,
solver.timeout 1) in 3.2 s``). ``--quiet`` prints only what needs attention,
``--list-functions`` lists what a run would verify without verifying it,
``--function=PATTERN`` reports only the functions a glob pattern matches,
with the verdicts a whole run gives, ``--time-report`` says where the run and
each function spent their time, a line on a terminal counts the functions
done, and
the ``Verified: spec axiom: f`` line of a spec that needs no check is printed
only with ``--verbose``. ``--help`` shows the default of ``--timeout``
(:doc:`language/tooling`).

**Ctrl-C stops the run.** Ctrl-C printed an LLVM crash report and the run went
on, or crashed. It now stops every solver at once, reports each unfinished
function as ``Interrupted``, and exits with status 130
(:doc:`language/tooling`).

**Options select their backend, and unused options are errors.**
``--lean-out`` and ``--lean-project`` select Lean and ``--unroll`` selects BMC;
an option the run would not use, such as ``--unroll`` with ``--backend=z3``, or
``--timeout`` and the other solver budgets with Lean export, which runs no
solver, is an error that names what it needs, where it was ignored
(:doc:`language/tooling`).

**Compiler errors stop their file, and headers are C++.** An error in a command
line was printed and then ignored, and a ``.h`` input was compiled as C. Now
the file with the error is not verified and ``cpp-verify`` exits with status 1,
and a header is C++ (:doc:`language/tooling`).

**Crash reports go to cpp-verify.** A crash asked for a report on LLVM's issue
tracker. It now names https://github.com/SwayamInSync/cpp-verify/issues/, in
``cpp-verify`` and in the ``clang++`` it is built with (:doc:`language/tooling`).

**Long expressions.** An expression with hundreds of operations used memory
with the cube of its depth, and one with thousands crashed. The cost is now
quadratic (a 250-term sum lowers in about 5 s instead of 120 s), and an
expression nested more than 256 operations deep is reported where it is
(:doc:`language/limitations`).

**Large functions take far less memory.** Each check of a function restated
every assumption before it as a copy, and the check's query, the function's
complete goal, and that goal's query copied them again, so memory grew with
the number of checks times the length of what came before them: verifying the
ULEB128 case study took 14.9 GB, and lowering it 53 s. Terms now share what
they repeat, and the checks of a module visit a shared term once: the case
study verifies within 0.9 GB and lowers in 2.5 s, and ``safe_fib.cpp`` lowers
in 1.9 s within 0.35 GB instead of 16 s and 4.7 GB. Verdicts, archives, hashes,
and IR dumps are unchanged; a Lean export names a large subterm that one
statement repeats once (:doc:`case-studies/llvm-uleb128`).

**Errors point at the code.** An error about a construct the verifier does not
represent named only the function, as in ``error: pick: unsupported statement:
SwitchStmt``. It now gives the file, line, and column, and shows the line with
a caret under the construct, as a compiler error does; its JSON record carries
the range (:doc:`language/tooling`).

**Errors name the construct, once.** The message gave Clang's class name
(``unsupported statement: CXXThrowExpr``), called a lambda ``aggregate
initialization and copying``, and called a string literal used as a pointer
``array-to-pointer decay of automatic storage``; each use of a variable whose
initializer was rejected added ``read of uninitialized local value``, and a
call without a contract was reported twice. The message now says what C++
calls the construct (``throw is unsupported: exceptions are not modeled``,
``lambdas are unsupported``), and each is reported once
(:doc:`language/tooling`). OpenMP directives, coroutines, atomic operations,
``__try``, ``typeid``, ``dynamic_cast``, ``va_arg``, and vector operations are
named the same way; a construct C++ has no name for is quoted (``this
expression `x ?: 1` is unsupported``), where its message gave Clang's class.

**C++20 rewritten comparisons.** ``a != b`` with only ``operator==``
declared, or ``5 == r`` with only ``R::operator==(int)``, was ``this
expression is unsupported (CXXRewrittenBinaryOperator)``. It is now the call
C++20 rewrites it to, ``!(a == b)`` and ``r == 5``, checked against that
operator's contract (:doc:`language/structs`).

**An unsupported construct costs its function alone.** One construct the
verifier does not represent, such as a ``switch``, stopped the file: no
function of it was verified. Now that function is ``Unresolved`` with reason
``construct.unsupported``, its first error's JSON record carrying the verdict,
and every other function is verified. A caller that relies on its contract is
``callee.contract``; a function whose contract is not represented leaves a
call of it ``construct.unsupported``; a function that reaches a spec the
verifier does not represent is ``construct.unsupported``. The exit status is 1
as before (:doc:`language/tooling`).

**Z3 errors.** A Z3 call that failed went unnoticed, and a later step could
report something unrelated. The query now ends ``Unresolved`` with reason
``encoding.failed`` and Z3's message (:doc:`language/tooling`).

**Memory limits.** Nothing bounded the memory a run took: a function whose
proof obligations, which repeat every assumption before each check, came to
hundreds of millions of nodes, or ``cppverify::reveal_with_fuel(fibo, 24)``,
took tens of gigabytes until the system stopped the run. ``--max-query-nodes``
now has a default, 4 million expression nodes, and bounds what is built for
one function as it is built, a node shared by several terms once; a function
over it is ``Unresolved`` with reason ``query.size-limit``, which names what
was too large. cvc5's scripts and archive records, which state shared terms
in full, are checked against it too. The new
``--memory-limit`` (default 8192 MB) bounds Z3's queries together and each
cvc5 process; a query that reaches it is ``Unresolved`` with reason
``solver.memory-limit``, also when cvc5's arithmetic library, GMP, is the
one that stops it (``GNU MP: Cannot allocate memory``)
(:doc:`language/tooling`).

**Parallel runs.** With more than one job, a function waiting for its own
queries could run another function's long query, delaying its result and
spending its ``--function-timeout``. A waiting function now runs only its own
queries (:doc:`language/tooling`).

**Documentation for each version.** The site showed only ``main``, so a user
of a release read about features their binary did not have. Its root now
documents the latest release, ``/X.Y/`` each release series (``/0.1/`` is
0.1.1), and ``/dev/`` the development version on ``main``. A banner on every
page names its version, and each release's archive and notes link to its own
series.

**Results that depended on load.** The complete query of a function without
spec functions had 500 ms before its obligations were solved one by one. On a
loaded machine, or in a slower build, it could give up on a counterexample
that an idle machine found in that time, and an obligation whose search does
not end then ran to the timeout: a false claim took minutes and ended
``Unresolved`` with ``solver.timeout``. That query now gets a fixed amount of
solver work (6 million Z3 resource units), with the timeout only as a bound
in time, so it stops where it would on an idle machine
(:doc:`language/tooling`).

**Counterexamples at the end of a range, under load.** When the solver's
first candidate needs a spec at a large argument, such as ``fibo(7310)`` for a
claim false only at ``n == 1``, the verifier searches for the least and
greatest values the argument may take and checks the models there. That
search had half of a refinement slice of wall-clock time, 250 ms at
``--timeout=10000``; an idle machine needs 12 ms for it, but a loaded one
could run out, and the function ended ``Unresolved`` with ``spec.fuel``. On
macOS CI that happened to ``strictly_grows`` in ``induction_schemes.cpp``,
and with 32 runs sharing two cores to 10 of 32. The search now has a budget of
solver work (2 million Z3 resource units) and of the CPU time of its own
thread (the same half slice), which the load of other processes does not use
up, so it stops where it would on an idle machine; all 32 runs fail with the
counterexample (:doc:`language/tooling`).

**cvc5 1.4.** Every query over sets, multisets, and maps failed with cvc5 1.4,
which requires extended arrays for constant arrays; such a query now enables
them itself. CI now runs the test suite with cvc5 1.1.2 and 1.4.2, and
``cpp-verify --version`` names that range and reads the version of cvc5 1.4,
which it showed as ``unknown`` (:doc:`language/tooling`).

**Lean proofs stay with their goals.** A goal of a Lean project was named by
its function and its position among the function's obligations, and a spec
body by the position of its module in the file. Reordering two
postconditions gave each proof the other's goal, which the kernel rejected,
and a function inserted earlier in the file renamed the spec bodies every
later proof unfolds. A renamed function lost its proofs, and proofs of goals
that were gone stayed among the proof files. A goal is now named by its
function and the hash of its statement, its proof file lives in the
function's directory and records that hash, and every regeneration puts
each proof with the goal of its statement: a renamed function takes its
proofs along with the names they use, a proof whose statement changed or
whose function is gone is kept in ``Stale/`` with a note, and it comes back
when a goal has its statement again. A fallback run leaves the proofs of
what its solver settles alone. ``--lean-prune-stale`` deletes what
``Stale/`` keeps. A project 0.1 generated is moved to the new names with
its proofs (:doc:`book/part-ii/ch17-backends-modular-calls`).

**Lean goals as hypotheses.** A Lean goal was one disjunction, the negation of
every assumption before what it must show, and a proof picked its way to the
conclusion by counting disjuncts (``right; right; right``) with nothing to
say which was the precondition and which a callee's postcondition. Each goal
now also has a readable form, its assumptions as hypotheses named by where
they come from, such as ``h_pre_1``, ``h_call_next_2``, ``h_inv_1``, or
``h_x_1`` for the definition of ``x_1``, and a bridge from that form to the
goal, which the kernel checks with the generated file. A new proof file
starts from the readable form with every name introduced; a proof of the
goal itself still checks (:doc:`book/part-ii/ch17-backends-modular-calls`).

**Lean proofs cppverify_auto finds.** Every goal of a Lean project was a stub,
each ``True`` included, so a project of a few functions needed tens of proofs
before it certified. Each new goal is now first given to ``cppverify_auto``, a
tactic the project carries in ``CppVerify/Auto.lean``: it tries ``grind``; then
memory stores as the functions they define and machine arithmetic as integers,
before ``grind``; then ``decide`` and ``simp_all``, each with a budget of its
own, and it keeps a step only when its proof uses Lean's foundations alone. A
goal it proves gets that proof, and the export counts them, as in
``Exported: lean obligation: next (cppverify_auto proved 3 of 3 goals)``;
certification checks those proofs like any other. Any other goal gets a stub
that says it was tried, and it is tried again only by a later revision of
``cppverify_auto``. Of the goals of the test suite that Z3 proves, it proves
90%. ``--no-lean-auto`` writes stubs only, and with ``--backend=lean``,
``--jobs``, which was an error there, sets how many Lean processes automation
and certification run at once. Certification also builds the
proofs side by side and checks them in one Lean environment: the 33 goals of
one test took 204 s and now take 12 s
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**A Lean module per function.** A Lean project kept every goal of every
function in ``CppVerify/Generated.lean``, which every proof imported, so a
change to one function built every proof again, and certification compiled
every proof on every run. Each function's goals now have a module of their
own, ``CppVerify/Goals/<function>.lean``, the specs they apply are declared
once, in ``CppVerify/Specs.lean``, and a proof imports its function's goals,
``User``, and ``Auto``. A generated file is written only when its text
changes, and certification compiles a proof again only when it or a module
it imports changed: after a change to one of five functions, it compiles
that function's three proofs. ``lake build``, which failed for want of the
library's root module, builds every proof. A ``User.lean`` that 0.1 wrote,
which imports ``CppVerify.Generated``, keeps working
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**Collections in Lean.** A function whose obligations use a ``seq``, ``set``,
``multiset``, or ``map`` was ``Unresolved`` with reason ``logic.unsupported``
under ``--backend=lean`` and ``--lean-fallback``. They are now Lean values of
core types: a sequence is a ``List Int``, a set its membership test
(``Int → Bool``, since a set may be infinite), a multiset its counts, and a
map the value at each key it holds. Each operation is a function of the
generated prelude with the total meaning of ``<cppverify.h>``, and lemmas
state what each means for ``simp``, ``grind``, and proofs by hand.
``cppverify_auto`` revision 2 adds three steps after the others: machine
equalities as integer facts, collection equality element by element, and the
definition instances a goal states, by the bodies they name. Of the 112 goals
over collections in the test suite that Z3 proves, it proves 104, and
revision 1 86; most of the rest need induction over a recursive spec. Of
every goal the suite exports that Z3 proves, it proves 93.3%, where revision 1
proves 90.4%, and none fewer. Stubs that revision 1 wrote are tried again
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**Spec functions as Lean definitions.** Every spec function of a Lean project
was opaque, known to a goal only through the definition instances it states,
so a goal that needed a spec at another argument, or induction over it, could
not be proved. A spec is now a Lean definition when the pinned Lean proves
that it terminates by its ``cppverify::decreases`` measures, with exactly the
spec's value at every argument, and stays opaque otherwise. A proof may unfold
it or argue by induction over its recursion, and ``cppverify_auto`` revision 3
evaluates its applications at known arguments. Revision 3 also reads the
division and remainder of contracts and specs by their definitions, which
proves goals such as ``a / 2 >= 2`` for ``a >= 4``. Lean's verdict on each
spec is kept in the project, so a later export tries nothing
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**Lean projects from archives.** An obligation archive could reach Lean only
as the unchecked scratch-pad, and a bounded archive of BMC not at all.
``--obligation-in`` with ``--lean-project`` now writes a Lean project as a
source run of the same program does, with the same goals, specs, and proof
files, so a proof written for the source certifies the archive's goal;
``--lean-certify`` reports each module whose goals all certify as ``Proved
obligations`` ``[backend=lean]``, since replay checks a module alone. A
bounded module states its bound with its goals, in a project and in the
scratch-pad, and its result is read as BMC reads one: it is ``BoundedSafe``
when every goal but some unwinding goal certifies. Archives record each spec
function's termination measures and the source of each assumption of a goal,
which a project needs to define the spec and to name the goal's hypotheses;
a module keeps the specs its specs' measures apply
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**Counterexamples confirmed in Lean.** A counterexample the solver found was
checked by cpp-verify's own evaluator only. A fallback project now holds the
refutation of each certified failure, the failing goal stated as the project
states it and proved false at the model's values; ``--lean-certify`` checks it
with the kernel, and a failure it shows reads ``(confirmed in Lean)``. A
counterexample Lean cannot decide, as one that applies a ``cppverify::choose``,
stays a failure with a warning, and one Lean decides the other way would be
``Unresolved``, a disagreement, never a failure. Lean decides a quantifier
over a range of at most 4096 integers by trying each one, within the
heartbeats of a step of ``cppverify_auto``. The release gate's Lean row now
decides every case of its matrix: each valid one certified, each invalid one
refuted (:doc:`book/part-ii/ch17-backends-modular-calls`).

**Lean 4.35.0.** Lean projects pin ``leanprover/lean4:v4.35.0``. A project 0.1
generated, pinned to ``v4.32.2``, moves to the new pin the next time cpp-verify
writes it, with a warning; a proof that no longer builds needs updating for that
Lean. Certification ran elan's default toolchain, which need not be the pin,
since elan picks one by the working directory. It now names the pin, and
refuses a ``lake`` outside elan that reports another Lean
(:doc:`language/tooling`).

**clang-format.** A range footprint is written ``p[lo : n]``, not ``p [lo:n]``
(:doc:`language/tooling`).

**An undecided inductive predicate costs little.** A false claim such as
``pre(even(n)) post(n >= 0)`` about an inductive predicate took 42 s to
report as ``spec.fuel``, in 0.1.1 too: each check of a counterexample that
needed ``even(-1)`` searched derivation heights until the whole check ran out
of steps, and a check that ends that way keeps nothing for the next. The
search tried every height up to 1023 in turn, though a derivation of one
height is one of every greater height. It now tries doubling heights, under
a limit of work of its own, so the answer is the same for every
counterexample and is kept: the claim reports in 0.2 s with the same
message. Claims the old search decided slowly are faster too
(``reach(1, 100)`` over a graph of infinitely many nodes: 9 s, now 3 to
6 s), and
some it could not decide are decided (``reach(1, 200)``)
(:doc:`language/ghost-proofs`).

Testing
~~~~~~~

**Verdicts are checked against execution every night.** 484 contracted
functions over integers, pointers, and records are verified by Z3 in each
integer encoding, by cvc5, and by BMC, then compiled with
``-fsanitize=undefined`` and run on every input of small parameter types, or
on boundary values and samples. CI fails when a ``Verified`` function
misbehaves on an input its precondition admits, when a counterexample does not
reproduce, or when two backends decide differently
(:doc:`book/part-ii/ch17-backends-modular-calls`).

**Z3 releases pass a gate.** A Z3 release replaces the built-in one only when
cpp-verify built with it loses nothing that 4.13.4 decides: no proof of a
valid claim or model of a false one in the sequence benchmark, as the
verifier poses them, and no proof or certified failure of any Verify test
program, with no function Verified by one and Failed by the other
(``clang/utils/cppverify-z3-gate``). CI runs the gate every week for Z3's
newest release. 0.2 keeps Z3 4.13.4: 5.3.3, the newest, gains a proof in the
benchmark and loses none there, but on the test programs it loses two proofs
(``even_mod`` and ``count_reverse`` end ``spec.fuel``), as 4.16.0, 5.1.0, and
5.3.2 did, and it is slower where 4.13.4 refutes a function's complete query
at once (``certified_failure_attribution.cpp`` takes 31 s instead of 2 s).

**A Clang build in CI.** Linux CI built only with GCC, which accepts C++20
features in C++17 code without a word, while Apple Clang rejects some of
them: before 0.1.0, such code and code whose result depended on the order of
evaluation failed 53 tests on macOS. The Linux assertions build now uses Clang
18, which makes a C++20 extension in the verifier an error
(``-Werror=c++20-extensions``), and checks the verifier with clang-tidy for a
use after a move (``bugprone-use-after-move``). It found seven lambdas that
captured structured bindings, now named variables, and no use after a move.

**cvc5 and Lean on macOS.** macOS CI installed neither, so the 36 tests that
need cvc5 or Lean and run outside Linux, the backend fidelity gate among them,
ran only on Linux. They now run on macOS too, with cvc5 1.4.2 and the pinned
Lean.

**macOS 15 in CI.** GitHub retired its macOS 14 runners on 2026-11-02. macOS
CI and the nightly stability run now use macOS 15; a release is built on
macOS 15, still for macOS 13 and later, and its archive is tested on
macOS 26.

**std::abs with the macOS 26 SDK.** libc++ has defined ``std::abs`` of an
integer in ``std::__math`` since LLVM 20, and the verifier recognized it only
when declared directly in ``std`` or in the global namespace, so with the
macOS 26 SDK ``std::abs(a - b)`` was ``construct.unsupported`` ("call to
function without a verification contract: abs"). It is now its definition
wherever the library declares it within ``std``. Testing the release archive
on macOS 26 found this.

**std::abs of long on Windows.** The Windows C runtime defines ``abs`` of
``long`` and of ``long long`` with a ``const`` parameter (``inline long
abs(long const)``), which the verifier did not take for the library's, so
``std::abs(a - b)`` of two ``long`` values was ``construct.unsupported``
there, with the same message. The parameter's qualifiers no longer matter.
Running the Verify tests on Windows found this.

**The Verify tests on Windows.** Windows CI built the verifier and verified
one program. It now runs ``clang/test/Verify`` too. The first run passed 441
of 522 tests and found one bug: see *Templates with contracts on Windows*
under *Wrong results fixed*. The rest were tests that took a 64-bit ``long``
or the names of the Itanium ABI for granted, which now name their target
(``%linux_target``), and tests that need what Windows lacks (a signal sent
to one process, scripts run as programs), which are unsupported there.
``suite/windows_target.cpp`` verifies for the Windows target on every host.

**Sanitizers every night.** The verifier's own code is now built with
AddressSanitizer and UndefinedBehaviorSanitizer (``-DCPPVERIFY_SANITIZER``),
and every Verify test program runs through that build every night; a report
fails the job. The first run found the counterexample checker overflowing
its stack in 11 programs, since AddressSanitizer makes each level of its
nesting take many times the stack: the checker now continues on a fresh
stack once half of its own is used, so its nesting limit holds in every
build. It found no other memory error or undefined behavior in the verifier.
A program the verifier dies on without a sanitizer's report, such as a
failed assertion, fails the job too, and a program that gives no result in
time is reported with the stack of every thread and the queries it was
solving (:doc:`language/tooling`).

**The exhaustive ULEB128 decoder runs.** The suite skipped
``llvm_uleb128_decoder_exhaustive.cpp``, which classifies every input of
each length up to 11 and grew past 60 GB while lowering. It now verifies in
about 70 s within 4 GB and runs with the suite on Linux, inside an 8 GB
address space.

**The archive reader is fuzzed every night.** An archive given to
``--obligation-in`` is untrusted input. libFuzzer now runs the reader under
AddressSanitizer for half an hour every night, from the records of the test
programs' archives: any input must be rejected with an error or decode to
modules that validate, that are written again byte for byte with the same
hashes, whose canonical form is a fixpoint, and that the Z3, cvc5, and Lean
adapters lower. Its first run found a malformed record that crashed replay: a
product, quotient, or remainder with one operand made the validator read a
second one to describe the error. It is now ``malformed obligation term:
unexpected operand count`` (:doc:`language/tooling`).

**ThreadSanitizer every night.** LLVM, Clang, the verifier, and Z3 are also
built with ThreadSanitizer (``-DLLVM_USE_SANITIZER=Thread``), and every Verify
test program runs through that build with four jobs, a proof cache, and the
race backend where its tests race Z3 against cvc5; a report fails the job. A
TSan run used to crash or hang inside the runtime: the counterexample
checker's evaluation nests deeper than the 65536 frames of TSan's shadow
stack, which TSan does not check. The checker is now built without TSan's
function entry and exit hooks, its accesses still checked, and a TSan build
of ``cpp-verify`` stops with the offending stack if any other code nests that
deep. The first run found one data race in the verifier, on the source
manager's cache ("Source lookups from parallel failures" above)
(:doc:`language/tooling`).

**Z3 built with the configured flags.** The vendored Z3 was built with the
build's compilers only, so a flag in ``CMAKE_CXX_FLAGS`` that selects the C++
library, as ``--gcc-install-dir=`` does, reached LLVM and the verifier but not
Z3, which compiled against the default one. Z3's build now gets
``CMAKE_C_FLAGS``, ``CMAKE_CXX_FLAGS``, and ``CMAKE_EXE_LINKER_FLAGS`` as
configured. A ThreadSanitizer build checks at configure time that the C++
library can compile Z3's timed wait, which libstdc++ 14.1 to 14.3 and 15.1 to
15.2 cannot under TSan (GCC PR 121496), and says how to select another
(:doc:`language/tooling`).

**Releases built by their own Clang.** Each release archive was built by its
runner's host compiler, GCC on Linux and Apple Clang on macOS, so the two
platforms' binaries came from different compilers; before 0.1.0 that
difference showed as 53 failing tests on macOS, where the verifier depended
on the order in which arguments are evaluated. A release is now built in two
stages (``.github/workflows/cppverify-release-build.sh``): the host compiler
builds Clang, and that Clang builds the distribution, the built-in Z3
included, on both platforms.

Data formats
~~~~~~~~~~~~

Archives are ``cppverify.obligation/6``, which adds measures, the sources
of assumptions, where each variable version is defined, where each
source range begins, and where each check's condition and a callee's clause
lie, and reads ``/5`` to ``/1``; JSON diagnostics are
``cppverify.diagnostic/2``, ending with a ``cppverify.summary/1`` record, and
``--diagnostics-format=sarif`` writes SARIF 2.1.0. A module whose specs' measures apply other specs
keeps them, so its module hash changes; per-obligation hashes, and the proof
cache keyed by them, do not. JSON records may carry the statuses
``proved-obligations`` (archive replay) and ``interrupted`` (Ctrl-C), the
reasons ``interrupted`` and ``solver.memory-limit`` (``--memory-limit``), and
the check kinds ``unreachable`` and ``builtin-argument``;
``--time-report`` adds ``cppverify.time/1`` records, and ``--contracts-out``
writes ``cppverify.contracts/1`` records. Lean projects
pin ``leanprover/lean4:v4.35.0``, and each proof
file records the hash of its goal's statement (``cppverify-obligation-statement``
version 1, which leaves out the function's identity).

0.1.1
-----

A patch release of 0.1.0, on the same LLVM 23.1.3, with the same language and
data formats. Each fix changes how the verifier searches, or which entries the
proof cache keeps; none changes what a verdict means.

**Fixed: certified failures reported at once.** A false claim could take the
full query timeout, or end ``Unresolved`` with ``solver.timeout`` under load,
although the verifier had already found a certified counterexample for it.
Once a function's complete query is refuted, the individual obligations only
choose which failure is reported, the first in source order; they now get no
more time than the complete query had, and the complete query's
counterexample stands when they do not finish.

**Fixed: small counterexamples after a large one.** When the solver first
proposed a counterexample whose spec values are too large to compute
(``fibo`` at a billion, say), checking it used up the time of the search for a
small counterexample that follows, so a false claim could end ``Unresolved``
with ``spec.fuel`` on a loaded machine. The check's time is now its own. Such
a check still takes up to ``--certify-timeout``, so under heavy load the
result can still be ``spec.fuel``.

**Fixed: results that depended on earlier queries.** The Z3 backend solved
complete queries in one long-lived solver context, which with one job
(``--jobs=1``, as in the test suite) every function of a file shared. Z3 keeps
the state of the queries solved in a context, as far as an interrupted one
got, and that state steers its next search. On a loaded machine a false
claim could therefore end ``Unresolved`` with ``solver.timeout``, a file's
counterexamples could change from run to run, and after one function needed
an induction, every later query of the file only sought a proof. Every query
is now solved in a context of its own. A proof that fitted its time only in
an earlier query's context may now need a larger ``--timeout``.

**Fixed: counterexamples that only fast machines found.** When a model needs
spec values beyond the solver's unfoldings, the verifier tries the least and
greatest values the query allows for their arguments. It tried one end after
the other, and each end restarted from small steps after every overshoot, so
on slow cores the first end could use the whole of this probe's short budget,
and a false claim whose counterexample lay at the other end ended
``Unresolved`` with ``spec.fuel``. The ends now take turns, and each takes at
most about two checks per bit of its argument. This makes such results rarer,
not impossible: the probe keeps a short budget, so that it cannot hold up a
proof, and on a heavily loaded machine (the test suite on a 3-core macOS
runner) it can still run out.

**Fixed: proof cache pruning.** With ``--proof-cache`` and a limit small
enough to evict entries (``--proof-cache-max-entries``,
``--proof-cache-max-mb``), the cache was pruned after each function, which
could remove entries that functions verified at the same time had not looked
up yet. Whether such a function reported a corrupt entry (``cache.corrupt``)
or proved its obligations again then depended on scheduling. The cache is now
pruned once, after the run's last lookup, and a failure to prune is a warning
instead of ``cache-error`` telemetry on a result.

The solver's search depends on its search order, which differs between
platforms, so these showed more often on macOS arm64 (the known issue of
0.1.0). Time budgets are still wall-clock: a claim whose proof or
counterexample needs more time than its budget can end ``Unresolved`` on a
slow or loaded machine, and a larger ``--timeout`` gives it more.

0.1.0
-----

The first public release of cpp-verify: a Clang-based deductive verifier for a
documented subset of C++, with first-class contracts that Clang parses and
type-checks.

**Built on** LLVM 23.1.3. Z3 4.13.4 is built in. cvc5 (tested with 1.1.2) and
Lean 4.32.2 are optional and found on ``PATH``.

**Install.** Archives for Linux x86_64 and macOS arm64 are attached to the
release on GitHub; each holds ``cpp-verify``, ``clang``/``clang++``,
``clangd``, ``clang-format``, and Clang's headers. The macOS binaries are not
notarized; if macOS refuses to open one downloaded with a browser, run
``xattr -dr com.apple.quarantine`` on the unpacked directory. On other systems,
including Windows, build from source with ``setup.sh`` or ``setup.ps1``
(:doc:`index`).

**Language.** Every construct is written qualified, ``cppverify::pre(...)``,
or through an alias, ``cv::pre(...)``. ``-fverify-contracts`` includes
``<cppverify.h>`` implicitly and reserves no word, so every standard header
compiles. Sources in the earlier keyword syntax convert with
``clang/tools/cpp-verify/cppverify-migrate.py`` (:doc:`language/tooling`).

**Verification.** Function and loop contracts, spec and proof functions,
ghost code, quantifiers, ``cppverify::choose``, triggers, mathematical
collections, behaviors, inductive predicates, and automatic induction, over
integers, flat records, abstract buffers, scalar references, and constrained
pointer lifetimes. Backends: Z3 (default), cvc5, a strict Z3 and cvc5
portfolio, a race of both, bounded model checking, and Lean export and kernel
certification. On the solver backends ``Verified`` is a proof, a failure
(``error: verification failed``) is a counterexample checked against the true
definitions, and anything else is ``Unresolved`` with a reason. BMC reports
``BoundedSafe`` when no failure exists within its bound, Lean export
``Exported``, Lean certification ``Certified`` or ``Proved (z3+lean)``, and a
``[[cppverify::trusted]]`` contract ``Trusted``.

**Editors.** clangd from this release gives hover, go to definition, find
references, rename, and completion inside contracts, and clang-format lays
clauses out one per line (:doc:`language/tooling`).

**License.** cpp-verify, like LLVM, is distributed under the Apache License
v2.0 with LLVM Exceptions. Each archive includes ``LICENSE.TXT`` and, for the
built-in Z3, ``LICENSE-Z3.txt`` (MIT).

**Data formats.** Obligation archives ``cppverify.obligation/2`` (reads
``/1``), JSON diagnostics ``cppverify.diagnostic/1``, and semantic hash format
v4.

**Not yet verified.** Member functions, templates, floating point,
exceptions, lambdas, virtual dispatch, ``switch`` and range-``for``, and the
standard library's containers. Contracts on member functions are ignored with
a warning (``-Wcontract-unsupported``). A contracted function that uses one of
the others fails closed: the run stops with an error naming the construct and
reports no verdicts for the file. Contracts are not saved in precompiled
headers.
The full boundary is in :doc:`language/limitations`.

**Known issue.** The solver's time budgets are wall-clock, and Z3 does not
always search the same way on every platform. On macOS arm64, a false claim
that is hard for the solver is sometimes reported ``Unresolved`` (reason
``solver.timeout`` or ``spec.fuel``) where Linux reports its counterexample
within the same budget. Such a result is never a wrong verdict, and a larger
``--timeout`` gives the solver more time to settle it. 0.1.1 removes four
causes of such results; a claim that needs more time than its budget can still
end this way on a slow or loaded machine.
