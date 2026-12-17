# Selected Lean checks for vector moments

Use the [Lean 4.33.1 toolchain](lean-toolchain). The three files
import only Init. From the parent directory run

~~~
sh lean/check.sh
~~~

The [script](check.sh) checks the version, rejects proof placeholders,
runs each file with a single Lean thread and checks the axiom reports
against the number of theorem declarations. See the
[recorded output](check-output.txt) for the 19 declarations and
their standard Lean axioms. The platform in the version line may vary.

## Scope

* [Identities.lean](Identities.lean) checks eight deductions involving
  the saving from a skipped letter, the balance of the projected
  terms, the sampled column count, the repeated-list penalty,
  the weighted low return, the normalization in Proposition 4.1,
  the gain from two signed counts and the high-slot tail loss.
* [Parameters.lean](Parameters.lean) checks eight statements on
  the constants, moment inequalities, predictor slopes, limiting
  exponent and coefficient table. Here m, c, w and r are the four
  weights in Section 6. The quantities L and G are the two
  interpolation parameters $\Lambda$ and $\Gamma$ in Section 3.1.
* [Gains.lean](Gains.lean) checks three estimates in ordered
  commutative rings. The predictor lemma uses the lengths within
  the four intervals in Section 6.2. For the high gain take p as
  the resulting nonnegative term and q as zero. For the low gain
  the variables are in units of $1/30000000$. The target $60000306$
  represents $2t+0.00001$. The four hinges may take either branch,
  subject to the strip constraint, $B\ge B_{\min}$ and $g\ge0$.
  The two lower bounds on D suffice.

These are separate checks of the indicated deductions. The analytic
estimates, the identification of their inputs with these variables
and the passage to integers are in the [paper](../vector-moments.pdf).
There is no formalization of the whole progression theorem here.
