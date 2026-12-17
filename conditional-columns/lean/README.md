# Selected Lean checks for conditional columns

Use the [Lean 4.33.1 toolchain](lean-toolchain). The files use Init
and local definitions only. Run these commands in the parent directory.

~~~
python3 -I -B verify.py
sh lean/check.sh
~~~

The [script](check.sh) checks the version and source files, compiles
the local modules in a temporary directory, and compares the axiom
reports with the number of theorem declarations. The
[recorded output](check-output.txt) lists all 28 deductions. The
platform in the version line can vary.

## Scope

* [Identities.lean](Identities.lean) checks seven algebraic steps
  involving erasure, the smaller range for the class parameter,
  the weight inequality, the conditional entropy bound, the cost of
  suffixes, projection balance and the large alphabet estimate.
* [Parameters.lean](Parameters.lean) checks five statements on the
  rational inputs, including all thirteen rows of the table, the
  interpolation conditions, the combined coefficients for label 15
  and the limiting threshold.
* [Gains.lean](Gains.lean) checks the order and compatibility of
  breakpoints and the 29 tests on the last label. In the integer
  model, each coordinate is multiplied by `unit`, and each
  coefficient by `scale`. An affine constant uses the latter
  convention. The comparison to the margin uses both factors.
  The [verifier](../verify.py) regenerates these integers from the
  rational formulas and checks the complete block between the two
  markers. The division checks in Lean ensure exact evaluation of
  the minimizing class parameter.
* [First.lean](First.lean) and [Last.lean](Last.lean) check the
  fourteen remaining labels in two groups. The index counts the
  earlier scales, so it is one less than the label. These checks
  cover the signs of both slopes in the class parameter, the
  final rays, and the 226 values in Section 6.3.

The [paper](../conditional-columns.pdf) proves the analytic estimates,
their application, the sufficiency of the finite comparisons and
the interval bound. The numerical checks and algebraic steps have
the scope stated above. The full progression theorem is a written proof.
