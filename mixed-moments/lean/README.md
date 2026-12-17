# Selected Lean checks for mixed moments

Use the [Lean 4.33.1 toolchain](lean-toolchain). The three files
import only Init. From the parent directory run

~~~
sh lean/check.sh
~~~

The [script](check.sh) checks the version, rejects proof placeholders,
runs each file with a single Lean thread and checks the axiom reports
against the number of theorem declarations. See the
[recorded output](check-output.txt) for the 15 declarations and
their standard Lean axioms. The platform in the version line may vary.

## Scope

* [Identities.lean](Identities.lean) checks six deductions involving
  the flag count, the repeated-list penalty, the weighted low return,
  the entropy normalization in Proposition 4.1, the gain from the two
  signed counts and the high-slot tail loss.
* [Parameters.lean](Parameters.lean) checks seven statements on
  rational constants, the moment inequalities, the limiting exponent,
  the signs of the high coefficients and the coefficient table used
  in the low estimate. Here m, c, w and r are the four weights in
  Section 6. The quantities L and G are the two interpolation
  parameters $\Lambda$ and $\Gamma$ of Section 3.1.
* [Gains.lean](Gains.lean) checks the high estimate from the signs
  and the low estimate on the full strip, in ordered commutative
  rings. The high estimate uses abstract coefficients. The two
  terms p and q denote the weighted flag credit and lost baseline.
  For the low estimate, the inputs are in units of $1/30000000$.
  The target $60000306$ represents $2t+0.00001$. Each of the four
  hinges can take either branch and the two lower bounds on D suffice.
  The strip inequality and nonnegativity of g suffice even without
  separately imposing the lower bound on B.

These are separate checks of the indicated deductions. The analytic
estimates, the identification of their inputs with these variables
and the passage to integers are in the [paper](../mixed-moments.pdf).
There is no formalization of the whole progression theorem here.
