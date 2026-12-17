# Selected Lean checks for predictable columns

This supplement uses the [Lean 4.33.1 toolchain](lean-toolchain)
and imports only Init. With the pinned version installed, run
the following from the parent directory.

~~~
sh lean/check.sh
~~~

The [checker](check.sh) uses one Lean thread per file, checks the
version, rejects proof placeholders and checks the declarations printed
by Lean against the theorem counts. Compare your output with the
[recorded run](check-output.txt). The platform in the version line
may differ. The 14 declarations use only standard Lean axioms as
listed in the output.

## Scope

* [Columns.lean](Columns.lean) contains six deductions in ordered
  rings. They check the exponent lost to failed insertions, the
  diagonal bound for the right singular projection, interpolation
  of the column improvement, balancing the two cutoffs, combining
  the three estimates and retaining one unit of gain per flag.
* [Parameters.lean](Parameters.lean) verifies six statements on
  exact constants, ranks, signs, the limiting exponent, the scaled
  domain and the low coefficients. The names l and u refer to
  $2s/B_*$ and $2s/2.97$. The parameters c and p denote the
  averaging weight $0.674$ and the interpolation weight $0.084$.
* [Gains.lean](Gains.lean) verifies both scalar lower bounds of
  Section 5 over their full domains. The variables are in units
  of $1/2{,}000{,}000$, so the lower threshold $4{,}000{,}024$
  represents $2t+0.00001$. In the high estimate a and m denote
  the two high gains. The input cases distinguish whether the
  probability threshold has been met. In the low estimate the
  cover term D only needs two affine lower bounds. Each alphabet
  hinge may take either branch, including the one giving the
  positive part. The proof works even without the separate
  constraint $B\ge B_{\min}$.

The analytic estimates and their connections to these inputs appear
in the manuscript. The formal proofs cover neither the probability
and entropy arguments nor the entire progression theorem.
