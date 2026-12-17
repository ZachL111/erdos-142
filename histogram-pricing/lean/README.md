# Lean checks for histogram pricing

Use [Lean 4.33.1](lean-toolchain) and run the following from the paper directory.

~~~
sh lean/check.sh
~~~

The script checks all three files and compares the number of reported
dependencies with the number of declarations queried. The
[recorded output](check-output.txt) lists all 21 results. Each source
imports only Lean's Init library. The numerical tests use exact rational
arithmetic in the kernel. The symbolic inequalities hold in linearly
ordered commutative rings under their stated hypotheses.

## What the proofs cover

* [Overlap.lean](Overlap.lean) expands a sum over all subsequences of a
  finite list and proves the product upper bound. In the paper the list
  consists of the distinct labels in one planted row. The coefficient
  on a subset is its inclusion mass divided by the product of the
  corresponding noise means. The input bound also covers an empty
  coefficient smaller than one.
* [Pricing.lean](Pricing.lean) verifies the ratio inequality after
  removing a maximal violation, complementary slackness for finite lists
  of mark weights, the marginal mark calculation and the signed leaf
  saving. The inductive predicate `Account` records the normalized
  inequalities at the leaves and branches. Its induction theorem pays
  at most the depth budget times the sum of birth weights times the
  disclosure cost, even if some leaf savings are negative.
  `reverse_decoding` reconstructs a finite sequence of clean birth
  counts given the local consumption identities and the individual
  decoding rules. The remaining results check the cost of removing
  decorations, the assembly of the error terms and the comparison for
  a coarsening at a larger sample size.
* [Contact.lean](Contact.lean) verifies the fixed rational parameters
  and the symbolic contact argument. The equations
  $35t(1-g)=36$, $8c_0=16+g$, $gc_1=64$ avoid division. The
  theorem `contact_comparison` proves $u<t$ and
  $c_0<(3-(1-g)u)z$ whenever $35t>36$,
  $1\le u\le1+g/4$ and $c_1(1-z)\le c_0$. This covers both
  $u=1$ and the bounded multiplicity range.

## Scope

These files formalize selected finite and algebraic deductions.
The probability model, Poisson likelihood identity, entropy and
information estimates, existence of the optimizing distribution,
analytic passage to the asymptotic bounds, and the inherited list
and integer results remain in the written proof. In particular the
recursive bound assumes the local information inequalities. The
checks do not constitute a formal proof of the histogram theorem or
the integer progression bound.
