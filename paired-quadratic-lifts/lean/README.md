# Selected Lean checks for paired quadratic lifts

The [source](PairedQuadraticLifts.lean) imports Init and uses Lean 4.33.1. The [toolchain file](lean-toolchain) pins this version. With that release available, run the following from the paper directory.

~~~sh
sh lean/check.sh
~~~

The script checks the compiler version, runs Lean with one worker, prints the axioms of each theorem and checks the output against the permitted dependencies. The [recorded output](check-output.txt) reports 15 declarations. Eight integer deductions use only propext and Quot.sound. The remaining seven declarations use no axioms. The check uses kernel reduction for the finite tables and coefficient arithmetic.

## Correspondence with the paper

| Declarations | Coverage |
|---|---|
| five_interpolation, seven_interpolation | Five- and seven-position identities |
| seven_end_negative, seven_all_high | Two consequences of the seven-position inequalities |
| small_multiple, opposite_arcs, matching_arcs, single_high | Integer versions of the common congruence exclusions in Section 3.1 |
| five_area, five_two_high, five_one_high | Ordinary strip endpoints, area, 102 admissible ordered pairs and 85 screened triples, with zero violations |
| seven_area_and_bounds | Seven-term area and numerical inequalities |
| series_parameters, five_coefficient, seven_coefficient | Rational series arithmetic and strict comparisons of cubes at the stated decimal endpoints |

The five-term array stores strip endpoints in units of 1/324. For the second coordinate it uses units of 1/2592, adding 162 to the lower endpoints to represent the negative arc by a natural number. The high strip uses the enclosing interval in the pair test and the sum of the two arc lengths in the area calculation. For triples the outer loop first checks the first inequality of equation (6). The seven-term check uses units of 1/36 and 1/560.

For each normalized natural logarithm, the source floors 24 series terms in units of 10 to the power −24. The upper endpoint includes 25 extra units for rounding and the tail. The paper justifies this step analytically. The rational test multiplies out the comparison of each coefficient cube with the cubes of the adjacent decimal endpoints.

These are finite checks and selected deductions over integers. The real-variable argument, the independent rectangle test in [Python](../verify.py), the transfer to integer sets, the analytic series inequality and the cited inputs lie outside the Lean development.
