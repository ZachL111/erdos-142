# Lean 4 checks for multiscale restriction

The two source files import only Init. Use the
[pinned Lean 4.33.1 toolchain](lean-toolchain) and run the following
from the [paper directory](../).

~~~
sh lean/check.sh
~~~

The script compares the 100 literal input rows in the parameter file
with [witness.csv](../witness.csv), checks both Lean files and reports
the dependencies of 29 theorems. See the
[recorded output](check-output.txt). No external solver is used.
The script sends the shared definitions and ten disjoint groups of
scale proofs to Lean separately to bound memory use. Each group
checks ten consecutive rows. The other six parameter declarations
run together, and the algebra file is checked in full.


## [Algebra.lean](Algebra.lean)

Thirteen theorems over commutative or linearly ordered rings check
the following deductions.

| Part of the paper | Algebraic content |
|---|---|
| Section 3 | The restricted charge is above the rank exponent and gives the claimed gain after subtraction from the sampling exponent. |
| Section 6 | The cost of unordered covering indices, the entropy and divergence cancellation in the weighted return, and the channel loss when $\Gamma\le\Lambda$. |
| Section 7 | Combining the variational and pairing bounds, including errors, gives the coefficient of the global deficit. The second cover increases the high coefficient to $\Lambda-2\mu$. The information inequalities give the predictability gain, with a separate stability bound when the sampling thresholds change. |
| Section 8 | The blend identities with denominators cleared, the two-hinge expression for the cutoff, a bound on affine interpolation between endpoints, vanishing coverage beyond the cap intersection, and the tail slope on the upper edge. |

The analytic estimates are inputs to these algebraic deductions.
For example, the assembly theorem takes the entropy identity,
the variational estimate and the averaged pairing as hypotheses.

## [Parameters.lean](Parameters.lean)

Sixteen results check the ambient constants, order and endpoints of
the scales, numbers of positive weights, normalization, constraints
on all 191 experiments, contact conditions, and two negative controls.
The rational comparisons reduce in the Lean kernel. These checks
include the lower bounds on the minimum coverage coefficient and
the minimum low tail slope printed in Section 8.

The [Python verifier](../verify.py) performs the 101 label
minimizations. The proof that these finite tests suffice on the
whole domain is in Section 8. The Lean supplement leaves that
reduction, the tensor estimate, the probabilistic and entropy
arguments, and the integer theorem to the written proof.
