Integers
========

Integer semantics depend on where the value lives.

.. list-table::
   :header-rows: 1

   * - Kind
     - Semantics
   * - ``cppverify::spec``
     - Mathematical ``Int`` (unbounded, no overflow)
   * - ``constexpr`` in contracts
     - Machine integer (target width; unsigned wraps modulo ``2^N``, signed
       overflow must be proved absent)
   * - ``cppverify::proof`` / ``exec``
     - Machine integer (target width; unsigned wraps modulo ``2^N``, signed
       overflow must be proved absent)
   * - Contract arithmetic (``cppverify::pre``, ``cppverify::post``, invariants, assertions)
     - Mathematical ``Int`` on the values of C++ expressions

Contracts are mathematical, as in ACSL and Verus. ``+``, ``-``, ``*``,
``/``, ``%``, and unary ``-`` in a contract are exact, so
``cppverify::post(cppverify::result + 1 > cppverify::result)`` holds rather than overflowing. An implicit
conversion whose result C++ could change (a narrowing or a sign change) keeps
the value; a value-preserving one is an ordinary extension. Quantifier binders
are mathematical integers. A negative constant converted to an unsigned type
draws a warning, since the contract compares its exact value. An explicit
cast still converts and is checked; write wraparound explicitly as
``% 4294967296``.

Mathematical integers are unbounded, but ``/`` and ``%`` retain C++'s
truncate-toward-zero sign rules. Their total logical extension at a zero divisor
is quotient zero and remainder equal to the dividend. Executable machine
evaluation sites still emit a nonzero-divisor proof obligation.

Width and signedness
---------------------

Each machine integer's **bit width** comes from the target's data model
(``ASTContext::getTypeSize``), so ``int`` is checked at 32 bits and ``long`` /
``long long`` at 64 bits on an LP64 target. Mixed-width arithmetic
(``(long)a + b``) sign-extends the narrower operand, exactly as C++ does.
Narrow integers and extensions such as ``__int128`` retain their target widths;
the usual integral promotions are applied before arithmetic.

A character literal is an integer of its type: ``'0'`` is 48 as a ``char``,
``'\xff'`` is -1 as a signed ``char``, and ``L'A'`` is a ``wchar_t``.

.. code-block:: cpp

   int digit_value(char c)
     cv::pre('0' <= c && c <= '9')
     cv::post(0 <= cv::result && cv::result <= 9)
   {
     return c - '0';
   }

**Signedness** is tracked too, and it matters: signed overflow is undefined
behavior in C++, while unsigned overflow is *defined* modular wraparound. The
verifier treats them differently. Heap payloads are width-neutral mathematical
integers; typed loads and stores perform the required target-width conversions.

Solver encoding
---------------

How a machine integer reaches the solver is independent of its meaning.
``--int-encoding=bitvector`` uses solver bit-vectors. ``--int-encoding=integer``
uses mathematical integers kept in the type's range: every variable carries its
range, and every operation is reduced modulo ``2^N``, so wraparound, division by
zero, conversions, and overflow checks are exactly the bit-vector ones. Integers
combine far better with quantifiers and the heap, for example a 64-bit
``cppverify::forall`` over a buffer. The default ``auto`` uses integers for a query unless
it needs the bits of a non-constant operand (``a & b``, ``x << s``); masks such as
``x & 0xff`` and constant shifts are arithmetic and keep integers. Every mode
is exact, so none can turn a true claim into a failure or a false one into a
proof; the solver's speed differs, though, and a query one mode settles may
stay ``Unresolved`` within the timeout in another. Counterexample values are
the solver's choice and may differ between modes.

Bit operations with memory and quantifiers
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

Solvers are slow where bit-vectors meet integers, and a loop over the words of
a buffer has both: addresses and the loop's quantified invariant are integers,
the words are combined bit by bit. Under ``auto`` and ``integer``, a query with
a bit operation on a non-constant operand is therefore first tried with each
such operation as a function the solver knows only a few facts about:

- equal operands give equal results;
- the result is a value of the operation's type;
- ``a & b``, ``a | b``, and ``a ^ b`` do not depend on the order of their
  operands, and ``a & a``, ``a | a``, ``a ^ a``, and a zero operand are
  simplified;
- of unsigned operands, ``a & b`` is at most each operand, ``a | b`` is at
  least each, and ``a >> k`` is at most ``a``.

All of these are true of the real operations, so a proof found this way is a
proof. It is the proof a loop needs: the invariant says a word is ``old | t``,
the body stores ``old | t``, and nothing about the bits is asked.

.. code-block:: cpp

   void unite(unsigned long long *s, const unsigned long long *t, int nw)
     cv::pre(cv::valid(s, nw) && cv::valid(t, nw) && 0 <= nw)
     cv::modifies(s[0 : nw])
     cv::post(cv::forall(j, 0, nw, s[j] == (cv::old(s[j]) | t[j])))
   {
     for (int i = 0; i < nw; i = i + 1)
       cv::invariant(0 <= i && i <= nw)
       cv::invariant(cv::forall(j, 0, i, s[j] == (cv::old(s[j]) | t[j])))
       cv::invariant(cv::forall(j, i, nw, s[j] == cv::old(s[j])))
       cv::modifies(s[0 : nw])
       cv::decreases(nw - i)
     {
       s[i] = s[i] | t[i];
     }
   }

.. code-block:: text

   Verified: unite [backend=z3]

The attempt never reports a failure: what it does not prove is decided by the
exact encoding the mode selects, as before, and a counterexample always comes
from that. The attempt takes up to a quarter of the query's time and of
``--solver-rlimit`` (7.5 seconds when neither limit is set), and the exact
encoding has what is left of the time. A query that
``--int-encoding=bitvector`` puts on bit-vectors is not tried this way; where
the verifier retries an unresolved one on integers, the retry is.

A claim about the bits themselves, such as that setting bit ``b`` changes no
other bit, does not follow from those facts. State it as a
``cppverify::proof`` function over plain values: a query without memory is
decided on bit-vectors, quickly. Where the lemma is used, its statement and
the code name the same operations on the same operands, which is all the
attempt needs.

.. code-block:: cpp

   constexpr bool test_bit(unsigned long long w, int b) { return ((w >> b) & 1ULL) != 0; }
   constexpr unsigned long long set_bit(unsigned long long w, int b) { return w | (1ULL << b); }

   cv::proof void set_bit_test(unsigned long long x, int b, int c)
     cv::pre(0 <= b && b < 64 && 0 <= c && c < 64)
     cv::post(test_bit(set_bit(x, b), c) == (c == b || test_bit(x, c)))
   {
   }

   void insert(unsigned long long *w, int d, int n)
     cv::pre(cv::valid(w, d / 64 + 1) && 0 <= n && n < d)
     cv::modifies(w[n / 64])
     cv::post(cv::forall(k, 0, d,
         test_bit(w[k / 64], k % 64) == (k == n || cv::old(test_bit(w[k / 64], k % 64)))))
   {
     unsigned long long before = w[n / 64];
     cv::check(cv::forall(c, 0, 64,
         test_bit(set_bit(before, n % 64), c) == (c == n % 64 || test_bit(before, c)))) by {
       set_bit_test(before, n % 64, c);
     }
     w[n / 64] = set_bit(before, n % 64);
   }

.. code-block:: text

   Verified: set_bit_test [backend=z3]
   Verified: insert [backend=z3]

Division under a quantifier
~~~~~~~~~~~~~~~~~~~~~~~~~~~

C++ division truncates toward zero, and the solver's rounds down, so a
quotient is given to the solver as a case split on the signs of its operands.
A solver finds a quantified fact again by matching its terms, and a case
split cannot be part of such a term. For the variable of a quantifier whose
range starts at a non-negative constant, divided by a positive constant, both
agree, and the verifier writes ``k / 64`` and ``k % 64`` as the solver's own
``div`` and ``mod``. A fact stated for every ``k`` in ``[0, d)`` about
``w[k / 64]`` is then found again for the ``k`` of a later claim. A range
that may be negative keeps the truncating form:

.. code-block:: cpp

   int truncates(int x)
     cv::post(cv::forall(k, -3, 0, k / 2 >= -1 && k % 2 <= 0))
     cv::post(cv::forall(k, 0, 7, k / 2 * 2 + k % 2 == k && k % 2 >= 0))
   {
     return x;
   }

.. code-block:: text

   Verified: truncates [backend=z3]

Mandatory C++ definedness
-------------------------

Executable and ``cppverify::proof`` code must be well-defined C++. CppVerify therefore
generates path-sensitive safety obligations automatically; these checks are not
optional because a functional proof about an undefined execution would be
meaningless. Contracts get the same obligations, each clause where it is
evaluated (see :doc:`functions-loops`).

Core checks include:

.. list-table::
   :header-rows: 1
   :widths: 40 60

   * - Operation
     - Obligation
   * - signed ``+`` ``-`` ``*``, unary ``-``
     - does not overflow (at the operand's width)
   * - ``/`` and ``%``
     - divisor ``!= 0``
   * - signed ``/`` ``%``
     - not ``INT_MIN / -1`` (which overflows)
   * - ``<<`` and ``>>``
     - shift count is in range; before C++20, signed left shift satisfies the
       C++17 rule
   * - pointer loads and stores
     - base pointer is non-null and abstractly valid
   * - mathematical value converted to a machine type
     - value is in the type's range

**Unsigned arithmetic is never flagged** — C++ defines it as modular wraparound,
so the machine operation wraps modulo ``2^N``. Contract arithmetic is
mathematical, though: ``a + b`` in a contract is the exact sum, so a
contract that means the wrapped value says so with ``% 2^N``.

.. code-block:: cpp

   int abs_unguarded(int x) cv::post(cv::result >= 0)
   { return x < 0 ? -x : x; }

   int abs_guarded(int x) cv::pre(x > -2147483648) cv::post(cv::result >= 0)
   { return x < 0 ? -x : x; }

   unsigned mix(unsigned a, unsigned b) cv::post(cv::result == (a + b) % 4294967296)
   { return a + b; }

   unsigned mix_wrong(unsigned a, unsigned b) cv::post(cv::result == a + b)
   { return a + b; }

.. code-block:: text

   abs.cpp:2:18: error: verification failed: abs_unguarded [overflow] [backend=z3] [reason=counterexample]
       2 | { return x < 0 ? -x : x; }
         |                  ^~
   abs.cpp:2:18: note: counterexample: x = -2147483648
   Verified: abs_guarded [backend=z3]
   Verified: mix [backend=z3]
   abs.cpp:10:64: error: verification failed: mix_wrong [postcondition] [backend=z3] [reason=counterexample]
      10 | unsigned mix_wrong(unsigned a, unsigned b) cv::post(cv::result == a + b)
         |                                                     ~~~~~~~~~~~^~~~~~~~
   abs.cpp:10:64: note: counterexample: a = 1, b = 4294967295, result = 0
   abs.cpp:11:3: note: returns 0
      11 | { return a + b; }
         |   ^

Negating ``INT_MIN`` overflows, so ``abs_unguarded`` fails at the overflow
check with that input, and the precondition the tool asks for makes
``abs_guarded`` verify. ``mix_wrong`` claims the exact sum, which the
wrapped result is not when the sum reaches ``2^32``.

Memory bounds
-------------

Memory accesses are checked by default (``--check-ub``; ``--no-check-ub``
turns it off). Write ``valid(p, n)`` in a precondition to declare an extent:
every ``p[i]`` or ``*(p + i)`` access rooted at ``p`` must then prove
``0 <= i < n``, and pointer arithmetic must stay in ``[0, n]``. The marker
itself requires ``n >= 0`` and, for a positive extent, a non-null abstractly
valid pointer; extent zero permits null. A pointer without a ``valid``
declaration addresses a single object, so ``p[0]`` is fine and ``p[1]`` must
be proved inside that object, which fails. Typed pointer steps are converted
to target-byte offsets using ``sizeof(T)``, but bounds remain half-open
element bounds. The marker must be a positive top-level conjunction clause on
the bare pointer. See :doc:`pointers`.

Concrete extent, lifetime, alignment, and initialization metadata is tracked
for the bounded local scalar ``new``/``delete`` subset and for promoted
automatic objects (address-taken scalar locals, fixed local arrays, and their
enclosing records). General buffer
provenance and parameter-pointer extents remain abstract; see
:doc:`dynamic-storage` and :doc:`limitations`.

Lifted ``constexpr`` functions retain target machine widths. At each call the
verifier unfolds the body for C++ definedness checks, so signed overflow, invalid
shifts, and division undefined behavior cannot be justified by machine
wraparound.

Before C++20, signed left shift follows the C++17 rule: the left operand must
be nonnegative and the shifted value must fit the corresponding unsigned type.
This permits constructing the sign bit (for example, ``1 << 31`` for a 32-bit
``int``) while still rejecting values beyond the unsigned range. From C++20
(``-std=c++20``), a signed left shift is the value congruent to
``E1 * 2^E2`` modulo ``2^N``, as the standard defines, so ``-1 << 1`` is
``-2``; only the shift count must be in range.

The same function shows both rules. As C++17, doubling a negative value by a
shift is undefined, and the verifier finds the input:

.. cppverify-example: label doubled
.. cppverify-example: fails doubled

.. code-block:: cpp

   int doubled(int x)
     cv::pre(-1000 <= x && x <= 1000)
     cv::post(cv::result == 2 * x)
   {
     return x << 1;
   }

.. code-block:: text

   shift.cpp:5:12: error: verification failed: doubled [shift] [backend=z3] [reason=counterexample]
       5 |   return x << 1;
         |            ^
   shift.cpp:5:12: note: counterexample: x = -1

Compiled as C++20, with ``cpp-verify shift.cpp -- -std=c++20``, the same
function verifies:

.. cppverify-example: with doubled
.. cppverify-example: flags --extra-arg=-std=c++20

.. code-block:: cpp

   // doubled, as above

.. code-block:: text

   Verified: doubled [backend=z3]

Before 0.2 the C++17 rule applied in every language mode.

Calls crossing between mathematical ``cppverify::spec`` code and lifted machine
``constexpr`` code convert at each parameter and return boundary. A machine
result converts exactly to an unbounded integer; an unsigned result has already
wrapped at its target width, as C++ defines. A mathematical argument must fit
the machine parameter type.

A mathematical value never wraps into a C++ type:

- A spec result, and a length, element, or count of a spec collection,
  stays unbounded wherever it is used: in contracts and in ``cppverify::ghost`` and
  ``cppverify::proof`` code alike. Arithmetic, selections, and comparisons involving it
  are exact, and the implicit conversions of C++'s usual arithmetic
  conversions do not bound it, so ``cppverify::post(cppverify::result == total(x) + n)`` compares
  exact values and ``s.subrange(0, s.len() - 1)`` in a proof is exact. A
  comparison between a machine value and a mathematical one is exact.
- Storing such a value in a ``cppverify::ghost`` or ``cppverify::proof`` variable, passing it to a
  machine parameter, returning it, an explicit cast such as
  ``(int)total(x)``, and a bitwise operator applied to it convert it to a
  machine type. The conversion is defined only when the value fits, and it
  carries an ``overflow`` obligation instead of wrapping:

.. cppverify-example: fails too_big element

.. code-block:: cpp

   cv::spec int scaled(int x) { return x * 1000; }

   cv::proof void lemma(int x) cv::pre(x >= 0 && x <= 1000)
   { int value = scaled(x); }   // verifies: the value fits in int

   cv::proof void too_big(int x) cv::pre(x == 3000000)
   { int value = scaled(x); }   // FAILS (overflow): 3000000000 is not an int

   cv::proof void element(cppverify::seq s) cv::pre(s.len() > 0)
   { int x = s[0]; }            // FAILS (overflow): an element need not fit

- Executable code cannot call a spec function at all; see :doc:`ghost-proofs`.

Executable modular calls likewise apply Clang's formal-parameter and destination
conversions. Signedness, widening, and narrowing therefore occur before a
callee contract is instantiated and before a returned value is used by the
caller.

Enumerations
------------

A value of an enumeration type has the values C++ gives that type
([dcl.enum]/8), which are not just its enumerators:

- With a fixed underlying type (every ``enum class``, which is ``int`` unless
  it says otherwise, and every ``enum E : T``), the values are those of the
  underlying type.
- Without one (``enum E { ... }``), the values are those of the smallest
  bit-field that holds every enumerator. For ``{ Red, Green, Blue }`` that is
  ``0`` to ``3``; with a negative enumerator the range is signed.

Every executable or proof value of an enumeration type, wherever it comes
from (a parameter, a read from memory, a call's result, a variable after a
loop), is assumed to lie in that range. Converting an integer into an
enumeration without a fixed type is undefined behavior when the value is out
of range, so the conversion is an ``overflow`` obligation:

.. cppverify-example: fails unchecked

.. code-block:: cpp

   enum Color { Red, Green, Blue };

   int code(Color c)
     cv::post(0 <= cv::result && cv::result <= 3)
   {
     return c;
   }

   Color from_code(int v)
     cv::pre(0 <= v && v <= 3)
   {
     return static_cast<Color>(v);
   }

   Color unchecked(int v)
     cv::pre(-10 <= v && v <= 10)
   {
     return static_cast<Color>(v);
   }

.. code-block:: text

   Verified: code [backend=z3]
   Verified: from_code [backend=z3]
   colors.cpp:18:10: error: verification failed: unchecked [overflow] [backend=z3] [reason=counterexample]
      18 |   return static_cast<Color>(v);
         |          ^
   colors.cpp:18:10: note: counterexample: v = -1

``code`` may return ``3``: no enumerator has that value, but ``Color`` does.
With a fixed underlying type, every value of that type is possible:

.. cppverify-example: fails level

.. code-block:: cpp

   enum class Level : unsigned char { Low, Mid, High };

   int level(Level l)
     cv::post(0 <= cv::result && cv::result <= 2)
   {
     return static_cast<int>(l);
   }

.. code-block:: text

   levels.cpp:4:42: error: verification failed: level [postcondition] [backend=z3] [reason=counterexample]
       4 |   cv::post(0 <= cv::result && cv::result <= 2)
         |                               ~~~~~~~~~~~^~~~
   levels.cpp:4:42: note: counterexample: l = 3, result = 3
   levels.cpp:6:3: note: returns 3
       6 |   return static_cast<int>(l);
         |   ^

The range is a fact about machine values. In a ``cv::spec``, a parameter of an
enumeration type is a mathematical integer like any other, so a spec's claim
about it is proved without the range: ``cv::spec bool small(Color c)
cv::post(cv::result) { return c < 4; }`` fails at ``c = 4``.

Before 0.2 the range was not assumed where a value comes in, so a true
claim such as ``code``'s failed with a value no ``Color`` can hold (for
example ``c = 4294967295``).

Exact ``int`` boundaries
------------------------

CppVerify's permanent acceptance suite proves recursive and iterative
implementations against unbounded mathematical specifications while retaining
32-bit signed ``int`` execution:

- factorial is verified for ``0 <= n <= 12``; computing ``13!`` is rejected
  because ``6227020800`` is not representable;
- Fibonacci is verified for ``0 <= n <= 46``; computing ``F(47)`` is rejected
  because ``2971215073`` is not representable.

These are C++ representation limits, not arbitrary verifier cutoffs. The
negative cases exercise the same path-sensitive signed-overflow obligations as
ordinary executable code.
