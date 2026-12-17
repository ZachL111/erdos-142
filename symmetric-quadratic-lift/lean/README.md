# Lean checks for the symmetric quadratic lift

The [source](SymmetricQuadraticLift.lean) imports Init on the [pinned release](lean-toolchain) of Lean 4.33.1. From the paper directory run

~~~sh
sh lean/check.sh
~~~

The script checks the version, runs a single Lean worker, prints the axioms of each theorem and checks the output against the permitted dependencies. The [recorded output](check-output.txt) contains 12 declarations. The four interval deductions use propext and Quot.sound. The remaining eight arithmetic declarations use no axioms.

## Interval deductions

For the theorem named **forbidden**, multiply the original displacements by four and lift the first three intervals so that their lower endpoints are zero. The other five lifted lower endpoints are $4a,4b+2,4c,4d,4e+2$. Every hypothesis with four indices is the integer constraint on these endpoints from the corresponding divided difference in Section 3.1. A subset of the necessary constraints suffices for the contradiction.

The three **radial** deductions use a separate form of the slope calculation. At a radius $s$ the weight $w_s$ is a square or a triangular number. For three increasing radii $i,j,k$, use the signed vector

$$
(w_k-w_j,\; -(w_k-w_i),\; w_j-w_i)
$$

divided by the gcd of its entries. This annihilates affine functions of the weight. The absolute weighted sum of the scaled lower endpoints is at most the scaled interval width times the sum of the positive weights. It is strictly smaller when every residual lies strictly inside the interval. Round the resulting bounds using integrality. The three-index hypotheses are obtained this way.

Since $w_0=0$ and $w_1=1$, subtraction of an integer-valued affine function of $w_s$ normalizes the integer shifts at the first two radii to zero. This preserves all divided differences and the weighted sum with $E$.

| Declaration | Scaled lower endpoints after normalization | Conclusion |
|---|---|---|
| radial_4 | $0,0,2a,2b,2c+1,2d$ | Closed width $2/3$ after doubling is impossible |
| radial_6 | $t,0,3a+1,3b+t,3c$ | Open width 1 after tripling forces $E(V)=-2/3$ |
| radial_7 | $t,u,3a,3b+1-t$ | Open width 1 after tripling forces $E(V)\le0$ |

Here $t,u$ are the binary marker values. The last two claims use the fact that the weighted sum of the scaled lower endpoints equals $-3E(V)$. The source omits hypotheses that are unnecessary for the respective conclusions.

## Other arithmetic

- **moment_values** and **radial_moments** check the weighted cancellations and fourth or second moments.
- **shift_parameters** and **curvature_margins** check the parameter identities and inequalities using the three rational integrals computed in [Python](../verify.py).
- **coloring_and_volume**, **projection_slack** and **score_slack** check the rational estimates used in the size, perturbation and positivity arguments.
- **gap_constants** checks arithmetic used for the coarse bounds on the coefficient improvement.

The Lean checks take the listed displacement patterns and integral values as inputs. The equality classification, marker enumeration, calculation of the integrals and finer logarithm enclosures are Python checks. The paper supplies the reductions to these finite tests, the analytic arguments, the binning and the integer construction.
