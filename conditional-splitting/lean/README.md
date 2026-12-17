# Selected Lean checks for conditional splitting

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
may differ. The 17 declarations use only standard Lean axioms as
listed in the output.

## Scope

* [Moment.lean](Moment.lean) has eight deductions. The first two
  verify the one-step multiplier bound and the final energy inequality
  in Lemma 3.1. The next four verify the kernel exponents, the effect
  of inverting the adjoint on a singular value band and the interpolation
  giving the $\lambda b/5$ gain. The last two check the balancing and
  blending identities in Proposition 5.1. Exponents are represented in
  an ordered ring with denominators cleared. The logarithmic error terms
  are treated in the manuscript.
* [Parameters.lean](Parameters.lean) verifies seven statements about
  rational constants, signs, ranks, the exponent threshold, the scaled
  domain and both tables of coefficients in Section 6. The names
  l and u denote $2s/B_*$ and $2s/3.8$. The weights w, y and c are
  the three averaging weights. The letter p denotes the interpolation
  weight $0.341$ in the first experiment.
* [Gains.lean](Gains.lean) verifies the high and low inequalities for
  the collected coefficients in Section 6 over the full domains. The
  variables $B,g,d$ and the two low hinge arguments are in units of
  $1/2{,}000{,}000$. The resulting lower threshold $4{,}000{,}024$ in
  those units is $2t+0.00001$. In the high theorem x denotes the
  positive part of $d-(A+s)$ in scaled units. The two insertion terms
  use the high common denominator. In the low theorem the cover term
  only needs its two affine lower bounds. The two hinges can each take
  either branch, including the one realizing the positive part.

The manuscript supplies the connections between the abstract inputs
and the analytic estimates. Conditional probabilities, the tree
construction, tensor and entropy arguments, sampling and the passage
to integers are outside the formal coverage. These files do not
formalize the full theorem or Erdős problem 142.
