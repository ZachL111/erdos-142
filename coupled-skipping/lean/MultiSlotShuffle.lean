import Init
open Std Lean.Grind

namespace MultiSlotShuffle
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Gibbs posterior decomposition combined with the joint-merge bucket
    optimization bound (Section 6). Clearing the denominator `t + (c - 1) * nu`
    gives the exact linear inequality with factor `lambda2` satisfying
    `lambda2 * (t + (c - 1) * nu) <= 2 * (s - nu)`. -/
theorem shuffle_return_elimination
    {TJ Hq Gshuf Ed HPi I C N M D eth s nu t c lam2 : R}
    (hc1 : 1 ≤ c)
    (hEd : 0 ≤ Ed)
    (hC : 0 ≤ C)
    (hN : 0 ≤ N)
    (hlam2_nonneg : 0 ≤ lam2)
    (hlam2_le_one : lam2 ≤ 1)
    (hlam2_cap : lam2 * (t + (c - 1) * nu) ≤ 2 * (s - nu))
    (hGibbs : s * Ed - HPi + C + N ≤ Gshuf)
    (hHPi : HPi ≤ nu * Ed)
    (hI : I ≤ HPi)
    (hBucket : TJ - Hq ≤ c * D + c * eth + t * Ed + (c - 1) * I + C + M + N) :
    lam2 * (TJ - Hq) ≤ 2 * Gshuf + lam2 * (c * D + c * eth + M) := by
  have h1 : (c - 1) * I ≤ (c - 1) * (nu * Ed) := by
    have hI_le : I ≤ nu * Ed := le_trans hI hHPi
    have hcm1 : 0 ≤ c - 1 := by grind
    exact OrderedRing.mul_le_mul_of_nonneg_left hI_le hcm1
  have h2 : (s - nu) * Ed + C + N ≤ Gshuf := by grind
  have h3 : TJ - Hq ≤ c * D + c * eth + (t + (c - 1) * nu) * Ed + C + M + N := by
    grind
  have h4 : lam2 * (TJ - Hq) ≤
      lam2 * (c * D + c * eth + (t + (c - 1) * nu) * Ed + C + M + N) :=
    OrderedRing.mul_le_mul_of_nonneg_left h3 hlam2_nonneg
  have h5 : lam2 * ((t + (c - 1) * nu) * Ed) ≤ (2 * (s - nu)) * Ed := by
    have hassoc : lam2 * ((t + (c - 1) * nu) * Ed) = (lam2 * (t + (c - 1) * nu)) * Ed := by
      grind
    rw [hassoc]
    exact OrderedRing.mul_le_mul_of_nonneg_right hlam2_cap hEd
  have h6 : lam2 * (C + N) ≤ 2 * (C + N) := by
    have hCN : 0 ≤ C + N := by grind
    have hl2 : lam2 ≤ 2 := by grind
    exact OrderedRing.mul_le_mul_of_nonneg_right hl2 hCN
  grind

/-- Passing from the lower bound on `2 * Gshuf` to the single-sign iid
    low-word return inequality: given `hRet >= 2 * Hq + 2 * Gshuf - (Tbar + Dsum)`
    and `M = TJ - Tbar`, eliminating `2 * Gshuf` yields the exact return
    bound with entropy weight `(2 - lam2)` on `Hq`, marginal sum term
    `-(1 - lam2) * Tbar` (which is `>= -(1 - lam2) * TJ` since `Tbar <= TJ`),
    and KL coefficient `c * lam2`. -/
theorem low_word_return_combine
    {hRet Hq TJ Tbar Dsum Gshuf D eth c lam2 : R}
    (hShuf : lam2 * (TJ - Hq) ≤ 2 * Gshuf + lam2 * (c * D + c * eth + (TJ - Tbar)))
    (hTrans : 2 * Hq + 2 * Gshuf - Tbar - Dsum ≤ hRet) :
    (2 - lam2) * Hq - (1 - lam2) * Tbar - Dsum - lam2 * (c * D + c * eth) ≤ hRet := by
  grind

/-- When `t <= B0`, replacing `(t / B0) * (M + N)` by `M + N` is valid whenever
    `M >= 0` and `N >= 0` (cleared denominator `B0 >= t > 0`). -/
theorem margin_monotone_in_B0
    {t B0 M N : R}
    (htB0 : t ≤ B0) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    t * (M + N) ≤ B0 * (M + N) := by
  have hMN : 0 ≤ M + N := by grind
  exact OrderedRing.mul_le_mul_of_nonneg_right htB0 hMN

end MultiSlotShuffle

#print axioms MultiSlotShuffle.shuffle_return_elimination
#print axioms MultiSlotShuffle.low_word_return_combine
#print axioms MultiSlotShuffle.margin_monotone_in_B0
