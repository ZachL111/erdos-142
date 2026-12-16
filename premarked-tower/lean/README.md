# Selected Lean 4 checks

These two standalone Lean 4.33.1 files verify selected algebraic deductions, all 18 pre-marked tier geometry and memory-reset inequalities, and the exact 24-term `atanh` logarithm conversion without Mathlib.

## Running the checks

From this directory, with Lean 4.33.1 on `PATH` (or via `LEAN=/path/to/lean`):

```sh
sh check.sh
```

The script rejects `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, and `native_decide`, verifies that every `#print axioms` declaration uses only standard foundational axioms (at most `[propext, Classical.choice, Quot.sound]`, or zero axioms for kernel `decide` theorems), and rejects any compiler warning. Recorded output is in [check-output.txt](check-output.txt).

## Mapping to the manuscript

| File | Declarations | What is verified |
|---|---|---|
| `PreMarkedGeometry.lean` | `premarked_surplus_identity`, `marked_surplus_identity`, `premarked_case1_cancellation`, `marked_case1_cancellation`, `carry_minus_one_z_sum`, `memory_reset_case1_invariance`, `square_defect_identity`, `premarked_case2_strict_positivity`, `marked_case2_strict_positivity`, `heterogeneous_case2_H3`, `memory_safety_case2_H2`, `all_18_tiers_memory_and_geometry`, `marked_selector_and_chord_geometry` | Generalized pre-marked and marked surplus identities, exact Lemma 1 Case 1 / Lemma 2 cancellation, Carry `-1` conservation of `z'`, exact memory-reset invariance `sum h'_i = 0`, Lemma 3 square-defect identity, Case 2 strict surplus positivity, heterogeneous `(H3)` assembly, unified `(H2)` memory safety, and zero-axiom exact integer verification of all 18 pre-marked tiers (`2 * c_k >= -kappa * x_{min,k}`, parameter ranges, height gap, plateau reachability, `x_pre1 <= 1/2`), marked memory legality, selector `p`-independence, no-wraparound `w in (-1/10, 9/10)`, and all four two-region chord inequalities at `n = 73,728` |
| `ExactLogBounds.lean` | `oddLcm24_divisible`, `enclosures_well_formed`, `cnat_monotone_transfer`, `c4c_monotone_transfer`, `certify_C4c_bounds`, `certify_Cnat_bounds`, `sharpness_12_dec_bounds`, `beats_donahue_v3_and_continuum_ceiling` | Exact 24-term `atanh` rational enclosures for `ln(1/lambda)` and `ln(2)` at `lambda = 580,518,489 / 10^9` with zero `Classical.choice` across the entire file (six declarations use zero axioms; the two monotone transfer lemmas use only `propext`), certifying `C_{4c} < 2.505332039479 < 2.505332040`, `C_{nat} < 2.085825741950 < 2.085825742`, 12-decimal sharpness lower bounds, and strict improvement over Donahue v3 (`2.505332199`) and the 2D continuum ceiling (`0.5805184508`) |

## Scope

These files check the stated algebraic deductions, finite tier and global rational inequalities, and exact logarithm conversion bounds from their explicit hypotheses. The 67,555-node fixed-point operator inequality, all 19 marked and 54 pre-marked knot integrals, the quadratic concave slope envelope, the continuum `S`-proxy residual, and the signed linear-density chi bounds are verified in exact rational arithmetic by [verify.py](../verify.py). The continuous Fubini and Lebesgue operator reduction, compact trimming, and random affine transfer to integer progressions are proved in the manuscript [main.tex](../main.tex) and are not formalized in Lean 4 here.
