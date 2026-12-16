# Selected Lean 4 checks

These four standalone Lean 4.33.1 files verify selected algebraic deductions and exact integer contact inequalities from the manuscript over an abstract linearly ordered commutative ring (or `Int`) without Mathlib.

## Running the checks

From this directory, with Lean 4.33.1 on `PATH` (or via `LEAN=/path/to/lean`):

```sh
sh check.sh
```

The script rejects `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, and `native_decide`, checks that every `#print axioms` output uses at most `[propext, Classical.choice, Quot.sound]` (or zero axioms for kernel `decide` theorems), and rejects any compiler warning. Recorded output is in [check-output.txt](check-output.txt).

## Mapping to the manuscript

| File | Declarations | What is verified |
|---|---|---|
| `MultiSlotShuffle.lean` | `shuffle_return_elimination`, `low_word_return_combine`, `margin_monotone_in_B0` | Eliminating the Gibbs partition defect and nonnegative terms between the multi-slot shuffle lower bound and the joint-merge bucket optimization bound to obtain the low-word return inequality at coefficient `lambda_2`, plus `t <= B_0` monotonicity |
| `CoupledSkipping.lean` | `residual_rearrangement`, `psi_regime_below_xi`, `psi_regime_middle_identity`, `psi_monotone_in_xi_middle`, `psi_monotone_in_xi_tail`, `two_experiment_average` | Exact rearrangement `c_0(e+u) - c_eff w = c_0(e+u+w) - (c_0 + c_eff)w`, piecewise regimes of the skipping potential `Psi`, pointwise monotonicity in `xi` (hence in `A`), and convex averaging of two coupled experiments on shared `(H, J)` |
| `BlendCoefficients.lean` | `three_way_blend_identities`, `suffix_abel_residual_identity`, `generalized_c_gap`, `low_gain_monotone_in_coverage` | Three-way low-word information-coefficient balance (`w_1 + w_2 + theta = 1`), general `c <= 2` suffix Abel-summation residual identity `1 - theta a_0 - 2 mu - alpha_* = c_0`, generalized `c <= 2` variational gap inequality, and monotonicity of the low-slot gain in coverage |
| `ContactAssembly.lean` | `growing_kappa_assembly`, `bounded_kappa_assembly`, `exact_contact_A17351`, `exact_contact_A17352` | Abstract bounded- and growing-multiplicity contradiction assembly, plus exact integer arithmetic verification of all contact parameter inequalities and contradictions at `A_0 = 1.7351` (`< 1/3.7351`) and the high-margin showcase `A_0 = 1.7352` (`< 1/3.7352`) |

## Scope

These files check the stated algebraic deductions and exact integer inequalities from their explicit hypotheses. The analytic inputs, Bohr-host geometry, entropy-transport theorems, contact extraction, count-group interpolation, probabilistic skipping bounds, and integer embedding are proved in the manuscript [main.tex](../main.tex) and are not formalized in Lean 4 here.
