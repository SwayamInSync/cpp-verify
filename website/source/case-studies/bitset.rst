Bitset
======

A set of small integers as bits in a buffer of words, specified bit by bit.

A bitset keeps element ``n`` as bit ``n % 64`` of word ``n / 64``. Its
operations work on whole words, a union is one ``|`` per word, and what a
caller wants to know is about elements: after ``unite``, ``n`` is in the set
exactly if it was before or is in the other one. This case study follows
`Verifying a bitset in Verus and Lean
<https://willcrichton.net/notes/verus-lean-bitset/>`_, which builds the same
structure in Verus, and proves the same statements for a buffer the caller
owns.

It exercises what 0.3 adds for such code: loops over words proved without
looking inside a word, lemmas about bits proved on bit-vectors,
``cv::old`` in the checks of a body, ``cv::choose`` over a ``constexpr``
condition, and quantified facts about ``w[k / 64]`` and ``k % 64`` that the
solver finds again.

The code
--------

.. code-block:: cpp

   typedef unsigned long long u64;

   constexpr bool test_bit(u64 w, int b) { return ((w >> b) & 1ULL) != 0; }
   constexpr u64 set_bit(u64 w, int b) { return w | (1ULL << b); }
   constexpr int num_words(int d) { return d / 64 + (d % 64 != 0 ? 1 : 0); }

   cv::proof void set_bit_test(u64 x, int b, int c)
     cv::pre(0 <= b && b < 64 && 0 <= c && c < 64)
     cv::post(test_bit(set_bit(x, b), c) == (c == b || test_bit(x, c)))
   {
   }

   cv::proof void test_bit_or(u64 a, u64 b, int c)
     cv::pre(0 <= c && c < 64)
     cv::post(test_bit(a | b, c) == (test_bit(a, c) || test_bit(b, c)))
   {
   }

   cv::proof void subset_bits(u64 a, u64 b, int c)
     cv::pre((a & ~b) == 0 && 0 <= c && c < 64)
     cv::post(!test_bit(a, c) || test_bit(b, c))
   {
   }

   cv::proof void subset_witness(u64 a, u64 b)
     cv::pre((a & ~b) != 0)
     cv::post(cv::exists(c, 0, 64, test_bit(a, c) && !test_bit(b, c)))
   {
   }

   cv::proof void zero_bits(int c)
     cv::pre(0 <= c && c < 64)
     cv::post(!test_bit(0, c))
   {
   }

   bool contains(const u64 *w, int d, int n)
     cv::pre(cv::valid(w, num_words(d)) && 0 <= n && n < d)
     cv::post(cv::result == test_bit(w[n / 64], n % 64))
   {
     return ((w[n / 64] >> (n % 64)) & 1ULL) != 0;
   }

   void insert(u64 *w, int d, int n)
     cv::pre(cv::valid(w, num_words(d)) && 0 <= n && n < d)
     cv::modifies(w[n / 64])
     cv::post(cv::forall(k, 0, 64 * num_words(d),
         test_bit(w[k / 64], k % 64) == (k == n || cv::old(test_bit(w[k / 64], k % 64)))))
   {
     w[n / 64] = set_bit(w[n / 64], n % 64);
     cv::check(cv::forall(k, 0, 64 * num_words(d),
         test_bit(w[k / 64], k % 64) == (k == n || cv::old(test_bit(w[k / 64], k % 64))))) by {
       set_bit_test(cv::old(w[n / 64]), n % 64, k % 64);
     }
   }

   void clear(u64 *w, int d)
     cv::pre(cv::valid(w, num_words(d)) && 0 <= d)
     cv::modifies(w[0 : num_words(d)])
     cv::post(cv::forall(k, 0, 64 * num_words(d), !test_bit(w[k / 64], k % 64)))
   {
     int nw = num_words(d);
     for (int i = 0; i < nw; i = i + 1)
       cv::invariant(0 <= i && i <= nw)
       cv::invariant(cv::forall(j, 0, i, w[j] == 0))
       cv::modifies(w[0 : nw])
       cv::decreases(nw - i)
     {
       w[i] = 0;
     }
     cv::check(cv::forall(k, 0, 64 * nw, !test_bit(w[k / 64], k % 64))) by {
       zero_bits(k % 64);
     }
   }

   void unite(u64 *s, const u64 *t, int d)
     cv::pre(cv::valid(s, num_words(d)) && cv::valid(t, num_words(d)) && 0 <= d)
     cv::modifies(s[0 : num_words(d)])
     cv::post(cv::forall(k, 0, 64 * num_words(d),
         test_bit(s[k / 64], k % 64) ==
           (cv::old(test_bit(s[k / 64], k % 64)) || test_bit(t[k / 64], k % 64))))
   {
     int nw = num_words(d);
     for (int i = 0; i < nw; i = i + 1)
       cv::invariant(0 <= i && i <= nw)
       cv::invariant(cv::forall(j, 0, i, s[j] == (cv::old(s[j]) | t[j])))
       cv::invariant(cv::forall(j, i, nw, s[j] == cv::old(s[j])))
       cv::modifies(s[0 : nw])
       cv::decreases(nw - i)
     {
       s[i] = s[i] | t[i];
     }
     cv::check(cv::forall(k, 0, 64 * nw,
         test_bit(s[k / 64], k % 64) ==
           (cv::old(test_bit(s[k / 64], k % 64)) || test_bit(t[k / 64], k % 64)))) by {
       test_bit_or(cv::old(s[k / 64]), t[k / 64], k % 64);
     }
   }

   bool is_subset(const u64 *s, const u64 *t, int d)
     cv::pre(cv::valid(s, num_words(d)) && cv::valid(t, num_words(d)) && 0 <= d)
     cv::pre(cv::forall(k, 0, 64 * num_words(d), k < d || !test_bit(s[k / 64], k % 64)))
     cv::post(cv::result == cv::forall(k, 0, d,
         !test_bit(s[k / 64], k % 64) || test_bit(t[k / 64], k % 64)))
   {
     int nw = num_words(d);
     for (int i = 0; i < nw; i = i + 1)
       cv::invariant(0 <= i && i <= nw)
       cv::invariant(cv::forall(j, 0, i, (s[j] & ~t[j]) == 0))
       cv::decreases(nw - i)
     {
       if ((s[i] & ~t[i]) != 0) {
         cv::ghost { subset_witness(s[i], t[i]); }
         cv::ghost int wc = cv::choose(c0, 0, 64, test_bit(s[i], c0) && !test_bit(t[i], c0));
         cv::ghost int wk = 64 * i + wc;
         cv::check(wk / 64 == i && wk % 64 == wc);
         cv::check(test_bit(s[wk / 64], wk % 64) && !test_bit(t[wk / 64], wk % 64));
         cv::check(wk < d);
         return false;
       }
     }
     cv::check(cv::forall(k, 0, d,
         !test_bit(s[k / 64], k % 64) || test_bit(t[k / 64], k % 64))) by {
       subset_bits(s[k / 64], t[k / 64], k % 64);
     }
     return true;
   }

   // The operations compose: each says what it does to every bit of the
   // buffer, so the unused bits stay clear for is_subset.
   bool client(u64 *a, u64 *b, int d)
     cv::pre(cv::valid(a, num_words(d)) && cv::valid(b, num_words(d)) && 100 <= d)
     cv::modifies(a[0 : num_words(d)], b[0 : num_words(d)])
     cv::post(cv::result)
   {
     clear(a, d);
     clear(b, d);
     insert(b, d, 70);
     return is_subset(a, b, d);
   }

.. code-block:: text

   Verified: set_bit_test [backend=z3]
   Verified: test_bit_or [backend=z3]
   Verified: subset_bits [backend=z3]
   Verified: subset_witness [backend=z3]
   Verified: zero_bits [backend=z3]
   Verified: contains [backend=z3]
   Verified: insert [backend=z3]
   Verified: clear [backend=z3]
   Verified: unite [backend=z3]
   Verified: is_subset [backend=z3]
   Verified: client [backend=z3]

How the proofs go
-----------------

**The specification is about elements.** ``test_bit(w[k / 64], k % 64)`` says
that ``k`` is in the set. ``contains`` and ``is_subset`` answer for the
elements below the domain size ``d``; the operations that write say what
happens to every bit of the buffer, so the bits of the last word beyond
``d`` stay clear from ``clear`` on. That is what ``is_subset`` asks of its
first argument, and ``client`` shows the operations fit together. There is
no separate model of the set: the ``constexpr`` functions the code could
call are the vocabulary of the contracts.

**Loops are proved on words.** The invariant of ``unite`` says that the
words done so far are ``old | t`` and the others are untouched. The body
stores ``s[i] | t[i]``. Nothing in that proof looks inside a word, and the
verifier tries it that way first, with ``|`` as a function it knows only by
a few true facts (see :doc:`../language/integers`).

**Bits come from lemmas.** ``test_bit_or`` says what ``|`` does to one bit.
It is a ``cv::proof`` function over plain values with an empty body: the
solver decides it on bit-vectors by itself. After the loop, one
``cv::check(cv::forall(k, 0, 64 * nw, ...)) by { test_bit_or(...); }`` turns the
word-level invariant into the postcondition, and ``cv::old(s[k / 64])``
names the word the buffer held on entry.

**A failing test has a witness.** ``is_subset`` returns ``false`` when
``s[i] & ~t[i]`` is not zero. The postcondition then needs an element of
``s`` that is not in ``t``: ``subset_witness`` says a differing bit exists,
``cv::choose`` names its position ``wc``, and bit ``wk = 64 * i + wc`` is
the element. The three checks walk there: ``wk`` is in word ``i`` at
position ``wc``, so it is in ``s`` and not in ``t``, and it lies below
``d``, which is where the second precondition is used: the bits of the last
word beyond the domain are zero in ``s``.

**Ranges start at zero.** The precondition on the unused bits is written
``forall(k, 0, 64 * num_words(d), k < d || ...)`` rather than with a range
from ``d``: for a variable that starts at a constant zero, ``k / 64`` and
``k % 64`` reach the solver as its own quotient and remainder, which is
what lets it match one fact about ``w[k / 64]`` with another.

The set a buffer stands for
---------------------------

The contracts above quantify over elements. The same bitset can be
specified as Verus specifies it, by the set of integers a buffer stands
for (``clang/test/Verify/suite/bitset_view.cpp``):

.. cppverify-example: fragment

.. code-block:: cpp

   cv::spec cv::set view(const u64 *w, int nw) {
     return cv::set_of(k, 0, 64 * nw, test_bit(w[k / 64], k % 64));
   }

   bool contains(const u64 *w, int nw, int n)
     cv::pre(cv::valid(w, nw) && 0 <= n && n < 64 * nw)
     cv::post(cv::result == view(w, nw).contains(n));

   void insert(u64 *w, int nw, int n)
     cv::pre(cv::valid(w, nw) && 0 <= n && n < 64 * nw)
     cv::modifies(w[n / 64])
     cv::post(view(w, nw) == cv::old(view(w, nw)).insert(n));

   void clear(u64 *w, int nw)
     cv::pre(cv::valid(w, nw) && 0 <= nw)
     cv::modifies(w[0 : nw])
     cv::post(view(w, nw) == cv::set_empty());

   void unite(u64 *s, const u64 *t, int nw)
     cv::pre(cv::valid(s, nw) && cv::valid(t, nw) && 0 <= nw)
     cv::modifies(s[0 : nw])
     cv::post(view(s, nw) == cv::old(view(s, nw)).unite(view(t, nw)));

   bool is_subset(const u64 *s, const u64 *t, int nw)
     cv::pre(cv::valid(s, nw) && cv::valid(t, nw) && 0 <= nw)
     cv::post(cv::result == view(s, nw).subset_of(view(t, nw)));

The bodies and the lemmas about bits are the same, and the proofs keep
their shape: the loop invariants speak of words, and one
``cv::check(cv::forall(k, 0, 64 * nw, ...)) by { ... }`` after each loop
states the fact about bits, from which the equality of the two sets
follows member by member. The witness of a ``false`` ``is_subset`` comes
from a proof function over plain values, ``missing_bit(a, b)``, which
returns a bit of ``a`` that ``b`` lacks. A client then reasons with sets:
after ``clear``, ``insert(b, nw, 5)``, and ``unite(a, b, nw)``,
``view(a, nw).contains(5)`` holds and ``is_subset(b, a, nw)`` is true. The
twelve functions verify in about 20 seconds with one job.

What is different from the Verus version
----------------------------------------

- The buffer belongs to the caller (``cv::valid(w, num_words(d))``). The
  Verus bitset owns a ``Vec<u64>``; cpp-verify has no ``new[]`` and no
  library containers yet (see :doc:`../language/limitations`).
- ``unite`` does not return whether the set changed. The proof records the
  index of a changed word in a ghost variable and names its old value with
  ``cv::old``, which reads a local at its current value; it verifies, but
  not yet within the default timeout on every run, so it is not part of
  the case study.
- ``unite(s, t, d)`` is for two different buffers: a pointer the function
  writes through is assumed not to alias its other pointer parameters.
- A caller that needs ``is_subset`` to answer ``false`` has to name the
  element that is in one set and not in the other; the solver does not find
  it from the bit numbers alone.
