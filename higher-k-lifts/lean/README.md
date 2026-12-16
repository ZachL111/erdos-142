# Selected Lean 4 checks

This standalone Lean 4.33.1 file (`HigherKLifts.lean`) verifies 24 structural algebraic deductions, exact operator norms and lifting thresholds, exact Howell normal form bases over `Z/16Z` and `Z/27Z`, the mod-17 Frobenius finite-difference congruence and violating-pair enumeration, and the exact rational `atanh` master-table enclosures for all 20 new records without Mathlib.

## Running the checks

From this directory, with Lean 4.33.1 on `PATH` (or via `LEAN=/path/to/lean`):

```sh
sh check.sh
```

The script rejects `sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, and `native_decide`, rejects any compiler warning, and verifies that every `#print axioms` declaration uses zero `Classical.choice` (only `[]`, `[propext]`, or `[propext, Quot.sound]`). Recorded output is in [check-output.txt](check-output.txt).

## Mapping to the manuscript

| Section in `main.tex` | Declarations | Axioms | What is verified |
|---|---|---|---|
| Section 2 (Theorem 2.1) | `stage1_quad_expansion`, `stage1_exact_affine_theta1`, `stage1_symmetric_first_moment`, `stage1_box_energy_bound` | `[propext, Quot.sound]` | Exact quadratic `b^2` cancellation at `theta = 1`, position-symmetry first-moment vanishing `sum i * w_i = 0`, cell affineness with zero convexity gap, and the column-binning energy bound `eta * b_j^2 <= k * eps` |
| Sections 3 and 4 (Theorems 3.1, 3.2, 4.1) | `twosided_dual_strict_bound`, `monotone_mixed_exclusion_linearity`, `operator_half_l1_norms_exact`, `lifting_thresholds_and_moduli_exact` | `[propext, Quot.sound]` and `[]` | Strict two-sided unequal-interval dual contradiction, monotone linearity excluding all nonzero multiples `m_2 u_2 + m_3 u_3`, zero-axiom exact half-`L^1` norms (`4, 4, 7, 10, 57, 84, 126, 256`), Fine-Wilf overlap at Stage 2, and all sum-of-squares lifting thresholds and moduli |
| Section 5 (Theorems 5.1, 5.2) | `stage4_m16_excludes_higher_m2`, `howell_pivot_order_reduction`, `stage4_howell_m16_certified`, `stage4_howell_m27_k29_certified`, `stage4_howell_m27_k30_k31_certified` | `[propext, Quot.sound]` and `[propext]` | Constructive exclusion of `|m_2| >= 2` on `[0, 1/128)`, pivot divisibility-order decomposition over `Z/mZ`, and kernel verification of all 4 Howell invariants (strictly increasing pivots, divisibility/orders, Howell closure, and span containment of all 9 binomial columns) for `m = 16` (`k = 23, 24, 25`; `1,048,576` words) and `m = 27` (`k = 29, 30, 31` across all 3 residues; `59,049` words per family) |
| Section 6 (Theorem 6.1, Corollary 6.2) | `mod17_frobenius_binomials`, `mod17_delta17_congruence`, `stage5_component_rank_and_symmetry`, `stage5_violating_pairs_complete` | `[]` and `[propext, Quot.sound]` | Zero-axiom check that `17` divides `C(17, j)` for `1 <= j <= 16`, constructive proof that `17` divides `(Delta^17 v)_i - (v_{i+17} - v_i)` for every integer sequence `v`, connected-component rank bound `c >= r - t` and 17-symmetry, and zero-axiom exhaustive enumeration of all 13 violating `(k, t, r)` pairs across `k in {21, 23, 25, 27, 29, 31}` (including both `(23, 1, 5)` and `(23, 1, 6)`) |
| Section 1 and Section 7 (Theorem 1.1, Master Table) | `oddLcm12_divisible`, `enclosures_well_formed`, `rankin_monotone_transfer_n4`, `rankin_monotone_transfer_n5`, `certify_tier4_new_records`, `certify_tier5_new_records_17_to_24`, `certify_tier5_new_records_25_to_32` | `[]` and `[propext]` | Exact 12-term `atanh` rational enclosures (error `< 1.2 * 10^{-13}` on `[1, 2)`), constructive Rankin monotone transfer for `n = 4` and `n = 5`, and zero-axiom certification of all 20 new records (`C_12 < 7.406237` and `C_14 < 6.036812` through `C_32 < 9.098392`) with strict improvement over every prior Donahue (16 December 2026) record |

## Scope

All 24 declarations check cleanly with zero `Classical.choice` and zero warnings under `lean -j1 -M512`. The finite combinatorial and geometric witness certificates themselves (all Stage-1 matched-knot arrangement vertices, the 79-node Stage-2 binary tree and 27/29-node Stage-3 `Q_4` trees, all peeling and mixed duals, all two-sided unequal-interval word tables, all 1,048,576 `m = 16` and 177,147 `m = 27` Stage-4 Howell words, the automated Stage-5 shape-and-component coverage and `F_{1000003}` rank exclusions, and the 10 adversarial negative controls) are certified in zero-float exact rational arithmetic by [verify.py](../verify.py) using [witness_data.py](../witness_data.py). The continuous torus-to-integer lifting reductions, Rankin composition framework, alphabet trimming, sum-of-squares lifting, and thin-set random construction are proved in the manuscript [main.tex](../main.tex) and cited literature, and are not formalized end-to-end in Lean 4 here.
