# Finite comparisons and the change of list threshold

This supplement is part of [Shorter lists in the three-term progression problem](../shortened-transport.pdf).
It uses Lean 4.33.1 and imports only Lean's bundled libraries.
[Run output](check-output.txt) includes the result of printing the
axioms of every named theorem in the six source files.

## Running the checks

From the paper directory run

~~~sh
python3 -I -B verify.py
sh lean/check.sh
~~~

Use Python 3.10 or later. The Lean command uses the
[toolchain pin](lean-toolchain) with elan, or accepts the complete
path of a Lean 4.33.1 executable in the LEAN environment variable.
It builds into a temporary directory and removes it on exit.
The Python and Lean commands can run separately. The Python check
also verifies that the data and proof obligations are exactly the
ones obtained from the weight tables. To regenerate those four files
in a working copy, run

~~~sh
python3 -I -B verify.py --write-lean
~~~

## What is proved

[Transport.lean](Transport.lean) defines the price as a sum of
positive parts. The retained sum uses exactly the entries strictly
larger than the threshold. For an arbitrary list on a common integer
scale, with $0\le v\le t$, the theorem
`Shorter.Transport.transfer` takes the hypotheses

$$
3z\le T_{>t}+e_1,\qquad 2z\le P(t)+e_2
$$

and proves

$$
(3t-v)z\le tP(v)+(t-v)e_1+ve_2.
$$

This records the errors in equation (2) separately. The file also
checks the two threshold ratios on a common scale and the cleared
numerator of the strict margin for $\eta=1/k$.

[Tests.lean](Tests.lean) defines the predicates used in Section 18.
There are two data sets.

| Parameter range | Data | Checked obligations | Aggregate theorem |
|---|---|---|---|
| $0\le\nu\le0.004$ | [SmallData](SmallData.lean) | [SmallCheck](SmallCheck.lean) | `Shorter.small_checked` |
| $0.004<\nu\le0.1495$ | [LargeData](LargeData.lean) | [LargeCheck](LargeCheck.lean) | `Shorter.large_checked` |

Each aggregate theorem asserts that the environment checks succeed
and every supplied cut passes. The environment checks include the
algebraic identities for the row coefficients, the scale and order
conditions, and the positive coefficient on omitted entries.
At each cut a predictor is supplied. Its correction term is at most
zero and at most the correction at each required positive breakpoint.
The cut checks also test three slope bounds and the strict margin at
each of the indicated sizes. There are $31\cdot7+30\cdot5=367$
cut and size pairs. The strict lower bounds are $0.00054$ and
$0.00166$.

## Integer encoding

Each table uses a positive common denominator $S$. It clears the
coordinates, all row coefficients, the half scales, the size knots,
the chosen predictor values and the values of $g_*(B)$. The mass
unit is $10^{-13}$. The field $q$ is a moment order, kept as an
integer. The normalizer $M$ in mass units is the sum of all test
masses, excluding the separate global mass $b$. For example, the
gain comparison clears the denominator by multiplying the normalized
quantity by $6MS^3$. The right side uses the margin stored as an
integer in units of $1/S$. The sign comparisons have positive
multipliers throughout.

The proofs use kernel reduction of closed integer expressions and
list lemmas to combine the results. The mathematical meaning of the
encoding, the passage from the finite tests to all real parameters,
and the analytic arguments of the paper remain matters for review.
This supplement does not prove Theorem 1.1 in Lean.
