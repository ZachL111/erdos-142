# Selected deductions in Lean 4.33.1

Run `sh check.sh` from this directory with the pinned Lean toolchain.
The script checks the version, compiles each source using only `Init`,
and reports the axiom audit of 17 named theorems.
See [recorded output](check-output.txt).

* [Interpolation.lean](Interpolation.lean) proves the residual implication,
  the chord implication under a concavity hypothesis, iteration of a
  positive transfer with scaling, the eighths identity and several
  rational inequalities used in the local estimates.
* [Capacity.lean](Capacity.lean) checks the ordered two-value comparison,
  a balancing inequality, the rank-one identity, the masses of the
  extreme rows and the initial recurrence arithmetic.
* [Logarithms.lean](Logarithms.lean) adapts the [original logarithm checks](../../two-regime-tower/lean/)
  to the new rate. It checks the finite series arithmetic and endpoint
  comparisons and proves conditional monotonicity implications. The
  real logarithm series and its remainder estimate are justified in
  Section 6 of the paper.

The Python witness computations and the analytic proofs in the
[paper](../tower-interpolation.pdf) are separate from these declarations.
The audit reports the use of propositional extensionality, classical
choice and quotient soundness where applicable.
