import Init
open Std Lean.Grind

namespace PreMarkedGeometry

section Algebra
variable {R : Type} [CommRing R]

/-- Generalized pre-marked surplus identity (Section 1 and Lemma 1, Case 1/2).
    For a pre-marked state of tier `k` (`t = 0`, `z = x`, `q_shift = 0`,
    `b_k = B - 2 * m_k * d_k`, `2 * a = B - g`, and
    `2 * u_sigma = (b_k - g) * x - 2 * sigma * d_k`), we have identically
    `2 * a * z - (2 * q_shift + 2 * u_sigma) = 2 * d_k * (sigma + m_k * x)`. -/
theorem premarked_surplus_identity
    {B g m_k d_k sigma x : R} :
    let twoA := B - g
    let b_k := B - 2 * m_k * d_k
    let twoQShift : R := 0
    let twoUSigma := (b_k - g) * x - 2 * sigma * d_k
    twoA * x - (twoQShift + twoUSigma) = 2 * d_k * (sigma + m_k * x) := by
  dsimp
  grind

/-- Marked-state surplus identity (Lemma 1, Case 1/2, `t > 0`).
    With `z = x + sigma * t`, `2 * q_shift = -g * sigma * t`,
    `b(t) = B * (1 - 3 * t) - 6 * delta`, `2 * a = B - g`, and
    `2 * u_sigma = (b(t) - g) * x - 2 * sigma * delta`, we have identically
    `2 * a * z - (2 * q_shift + 2 * u_sigma) = (B * t + 2 * delta) * (sigma + 3 * x)`. -/
theorem marked_surplus_identity
    {B g t delta sigma x : R} :
    let twoA := B - g
    let b_t := B * (1 - 3 * t) - 6 * delta
    let z := x + sigma * t
    let twoQShift := -g * sigma * t
    let twoUSigma := (b_t - g) * x - 2 * sigma * delta
    twoA * z - (twoQShift + twoUSigma) = (B * t + 2 * delta) * (sigma + 3 * x) := by
  dsimp
  grind

/-- Exact Case-1 cancellation for three pre-marked children sharing tier `k`
    (same `m_k, d_k`) with `sigma1 + sigma2 + sigma3 = 0` and
    `x1 + x2 + x3 = 0` (Lemma 2 and Lemma 1, Case 1). -/
theorem premarked_case1_cancellation
    {B g m_k d_k sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let b_k := B - 2 * m_k * d_k
    let u1 := (b_k - g) * x1 - 2 * sigma1 * d_k
    let u2 := (b_k - g) * x2 - 2 * sigma2 * d_k
    let u3 := (b_k - g) * x3 - 2 * sigma3 * d_k
    u1 + u2 + u3 = 0 := by
  dsimp
  grind

/-- Exact Case-1 cancellation for three marked children sharing `(t, delta)`
    with `sigma1 + sigma2 + sigma3 = 0` and `x1 + x2 + x3 = 0`. -/
theorem marked_case1_cancellation
    {B g t delta sigma1 sigma2 sigma3 x1 x2 x3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0)
    (hx : x1 + x2 + x3 = 0) :
    let b_t := B * (1 - 3 * t) - 6 * delta
    let s1 := -g * sigma1 * t + ((b_t - g) * x1 - 2 * sigma1 * delta)
    let s2 := -g * sigma2 * t + ((b_t - g) * x2 - 2 * sigma2 * delta)
    let s3 := -g * sigma3 * t + ((b_t - g) * x3 - 2 * sigma3 * delta)
    s1 + s2 + s3 = 0 := by
  dsimp
  grind

/-- Exact Carry `-1` conservation of `z'` in Lemma 2 (scaled by `3` to avoid
    division): on two direct branches (`3 * z'_i = 3 * g * z + 6 * w_i - 1`)
    and one reflected branch (`3 * z'_2 = -6 * g * z + 8 - 12 * w_2`),
    `w_1 + w_3 - 2 * w_2 = -1` implies `3 * (z'_1 + z'_3 + z'_2) = 0`. -/
theorem carry_minus_one_z_sum
    {g z w1 w2 w3 : R}
    (hcarry : w1 + w3 - 2 * w2 = -1) :
    let tz1 := 3 * g * z + 6 * w1 - 1
    let tz3 := 3 * g * z + 6 * w3 - 1
    let tz2 := -6 * g * z + 8 - 12 * w2
    tz1 + tz3 + tz2 = 0 := by
  dsimp
  grind

/-- Exact memory-reset invariance in Lemma 2 / Lemma 1 Case 1:
    whenever all three children share a common parent and therefore a common
    `(t', f_common)` (where `f_common` is `2 * c(t')`, `2 * c_{k'}`, or `-kappa * x`)
    with `h'_i = sigma'_i * f_common` and `sigma'_1 + sigma'_2 + sigma'_3 = 0`,
    both `sum h'_i = 0` and `sum (2 * q_shift'_i + h'_i) = 0` hold identically. -/
theorem memory_reset_case1_invariance
    {g t' f_common sigma1 sigma2 sigma3 : R}
    (hsig : sigma1 + sigma2 + sigma3 = 0) :
    let h1 := sigma1 * f_common
    let h2 := sigma2 * f_common
    let h3 := sigma3 * f_common
    let q1 := -g * sigma1 * t'
    let q2 := -g * sigma2 * t'
    let q3 := -g * sigma3 * t'
    h1 + h2 + h3 = 0 ∧ (q1 + h1) + (q2 + h2) + (q3 + h3) = 0 := by
  dsimp
  grind

/-- Lemma 3 exact square-defect identity (scaled by `2`):
    with `m = w1 + w3 - 2 * w2`, we have
    `2 * (w1^2 + w3^2 - 2 * w2^2) = (w1 - w3)^2 + 4 * m * w2 + m^2`. -/
theorem square_defect_identity {w1 w2 w3 : R} :
    let m := w1 + w3 - 2 * w2
    2 * (w1 * w1 + w3 * w3 - 2 * w2 * w2) =
      (w1 - w3) * (w1 - w3) + 4 * m * w2 + m * m := by
  dsimp
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Lemma 1 Case 2 strict positivity of the pre-marked surplus when
    `sigma = 1`, `d_k > 0`, and `1 + m_k * x > 0` (i.e., `x > -1 / m_k`). -/
theorem premarked_case2_strict_positivity
    {B g m_k d_k x : R}
    (hd : 0 < d_k)
    (hx : 0 < 1 + m_k * x) :
    let twoA := B - g
    let b_k := B - 2 * m_k * d_k
    let twoUPlus := (b_k - g) * x - 2 * d_k
    0 < twoA * x - twoUPlus := by
  have h1 : 0 < d_k * (1 + m_k * x) := OrderedRing.mul_pos hd hx
  dsimp
  grind

/-- Lemma 1 Case 2 strict positivity of the marked surplus when
    `sigma = 1`, `B * t + 2 * delta > 0`, and `1 + 3 * x > 0` (i.e., `x > -1/3`). -/
theorem marked_case2_strict_positivity
    {B g t delta x : R}
    (hcoef : 0 < B * t + 2 * delta)
    (hx : 0 < 1 + 3 * x) :
    let twoA := B - g
    let b_t := B * (1 - 3 * t) - 6 * delta
    let z := x + t
    let twoQShift := -g * t
    let twoUPlus := (b_t - g) * x - 2 * delta
    0 < twoA * z - (twoQShift + twoUPlus) := by
  have h1 : 0 < (B * t + 2 * delta) * (1 + 3 * x) := OrderedRing.mul_pos hcoef hx
  dsimp
  grind

/-- Heterogeneous Lemma 1 (H3) assembly across arbitrary mixtures of unmarked,
    pre-marked, and marked children: if `z1 + z2 + z3 = 0` and every child has
    nonnegative surplus `2 * a * z_i - s_i >= 0`, then `s1 + s2 + s3 <= 0`. -/
theorem heterogeneous_case2_H3
    {twoA z1 z2 z3 s1 s2 s3 : R}
    (hz : z1 + z2 + z3 = 0)
    (h1 : 0 ≤ twoA * z1 - s1)
    (h2 : 0 ≤ twoA * z2 - s2)
    (h3 : 0 ≤ twoA * z3 - s3) :
    s1 + s2 + s3 ≤ 0 := by
  have hmul : twoA * z1 + twoA * z2 + twoA * z3 = 0 := by
    have : twoA * (z1 + z2 + z3) = twoA * 0 := congrArg (twoA * ·) hz
    grind
  grind

/-- Unified Lemma 1 (H2) memory safety on direct children (`sigma'_i = 1`):
    from `sum x_i <= 0` (implied by `sum z_i = 0`, `z_i = x_i + t_i`, `t_i >= 0`
    in Case 2, or `sum x_i = 0` in Case 1), `kappa >= 0`, `g <= 0`, `t'_i >= 0`,
    and termwise `h'_i >= -kappa * x_i`, we obtain
    `sum (-g * t'_i + h'_i) >= 0`. -/
theorem memory_safety_case2_H2
    {kappa g x1 x2 x3 t1' t2' t3' h1' h2' h3' : R}
    (hkap : 0 ≤ kappa)
    (hg : g ≤ 0)
    (hx : x1 + x2 + x3 ≤ 0)
    (ht1 : 0 ≤ t1') (ht2 : 0 ≤ t2') (ht3 : 0 ≤ t3')
    (hh1 : -kappa * x1 ≤ h1')
    (hh2 : -kappa * x2 ≤ h2')
    (hh3 : -kappa * x3 ≤ h3') :
    0 ≤ (-g * t1' + h1') + (-g * t2' + h2') + (-g * t3' + h3') := by
  have hneg : 0 ≤ -(x1 + x2 + x3) := by grind
  have hm : 0 ≤ kappa * (-(x1 + x2 + x3)) := OrderedRing.mul_nonneg hkap hneg
  have hng : 0 ≤ -g := by grind
  have hts : 0 ≤ t1' + t2' + t3' := by grind
  have hgt : 0 ≤ (-g) * (t1' + t2' + t3') := OrderedRing.mul_nonneg hng hts
  grind

end Algebra

section ExactTierCertificate

/-- Exact natural-number arithmetic representation of all 18 pre-marked tiers
    (`k = 1..18`) and global geometry parameters from Section 2 (`n = 73,728`).
    Negative constants are represented by their exact positive magnitudes
    (`g = -gAbs`, `c_k = -cAbs_k`, `c_0 = -c0Abs`), so every rational inequality
    is verified by exact cross-multiplication in Lean 4's GMP-backed `Nat`
    kernel with zero axioms and zero floating-point operations. -/
private def nVal : Nat := 73728
private def j0Val : Nat := 27172
private def j1Val : Nat := 31050
private def jPreStart : Nat := 30690
private def preWidth : Nat := 20
private def KPre : Nat := 18

-- B = n / (2 * j1) = 2048 / 1725
private def BNum : Nat := 2048
private def BDen : Nat := 1725
-- a = n / (4 * j0) = 4608 / 6793
private def aNum : Nat := 4608
private def aDen : Nat := 6793
-- g = B - 2*a < 0; positive magnitude gAbs = 2*a - B = 1985536 / 11717925
private def gAbsNum : Nat := 2 * aNum * BDen - BNum * aDen
private def gDen : Nat := BDen * aDen
-- T = 37 / 3450
private def TNum : Nat := 37
private def TDen : Nat := 3450
-- kappa = 7 / 1000
private def kapNum : Nat := 7
private def kapDen : Nat := 1000
-- d0 = 27 / 12500 (= d_max across all marked and pre-marked states)
private def d0Num : Nat := 27
private def d0Den : Nat := 12500
-- c0 = -9 / 20000 < 0; positive magnitude c0Abs = 9 / 20000
private def c0AbsNum : Nat := 9
private def c0Den : Nat := 20000

-- Tier k (1 <= k <= 18):
--   js(k) = 30690 + 20 * (k - 1), je(k) = 30690 + 20 * k
--   z_k = js(k) / 62100
--   m_k = 1 / (5/6 - z_k) = 62100 / (51750 - js(k))
--   d_k = 3 * (2*k - 1) / 50000
--   c_k = -(119 - 4*k) / 100000  (so cAbs_k = (119 - 4*k) / 100000 > 0)
--   b_k = B - 2 * m_k * d_k
private def tierCheck (k : Nat) : Bool :=
  let js : Nat := jPreStart + preWidth * (k - 1)
  let je : Nat := jPreStart + preWidth * k
  let twoJ1 : Nat := 2 * j1Val -- 62100
  let fiveSixthsNum : Nat := 51750 -- (5/6) * 62100
  -- m_k = twoJ1 / (fiveSixthsNum - js)
  let mkNum : Nat := twoJ1
  let mkDen : Nat := fiveSixthsNum - js
  -- m_{k+1} = twoJ1 / (fiveSixthsNum - je) (equals 3 for k = 18)
  let mk1Num : Nat := twoJ1
  let mk1Den : Nat := fiveSixthsNum - je
  -- d_k = 3*(2*k - 1) / 50000
  let dkNum : Nat := 3 * (2 * k - 1)
  let dkDen : Nat := 50000
  -- c_k = -cAbs_k where cAbs_k = (119 - 4*k) / 100000
  let ckAbsNum : Nat := 119 - 4 * k
  let ckDen : Nat := 100000
  -- b_k = B - 2 * m_k * d_k
  let bkPosLhs : Nat := BNum * mkDen * dkDen
  let bkPosRhs : Nat := 2 * mkNum * dkNum * BDen
  let bkNum : Nat := bkPosLhs - bkPosRhs
  let bkDen : Nat := BDen * mkDen * dkDen
  -- z_k - 4 * d0 = (js * d0Den - 4 * d0Num * twoJ1) / (twoJ1 * d0Den)
  let z4dLhs : Nat := js * d0Den
  let z4dRhs : Nat := 4 * d0Num * twoJ1
  let zMinus4dNum : Nat := z4dLhs - z4dRhs
  let zMinus4dDen : Nat := twoJ1 * d0Den
  -- x_{min,k} = (z_k - 4*d0) / B
  let xminNum : Nat := zMinus4dNum * BDen
  let xminDen : Nat := zMinus4dDen * BNum
  -- Check 1: strict positivity of subtracted quantities & parameter ranges
  let okPos : Bool :=
    js < fiveSixthsNum && je < fiveSixthsNum && 4 * k < 119 &&
    bkPosRhs < bkPosLhs && z4dRhs < z4dLhs
  let okMk : Bool := 29 * mkDen < 10 * mkNum && mkNum < 3 * mkDen
  let okDk : Bool := 0 < dkNum && 32 * dkNum < dkDen && dkNum * d0Den <= d0Num * dkDen
  let okCk : Bool := 2 * ckAbsNum * kapDen <= kapNum * ckDen
  let okBk : Bool := 113 * bkDen < 100 * bkNum && bkNum * BDen < BNum * bkDen
  -- Check 2: x_{min,k} > 2/5 and exact memory legality 2 * c_k >= -kappa * x_{min,k}
  --   i.e., 2 * cAbs_k <= kappa * x_{min,k}
  let okXmin : Bool := 5 * xminNum > 2 * xminDen
  let okMem : Bool := 2 * ckAbsNum * kapDen * xminDen <= kapNum * xminNum * ckDen
  -- Check 3: Lemma 3 height gap sig * c_k > -1/10 (for sig = +1: cAbs_k < 1/10; sig = -2 is > 0)
  let okGap : Bool := 10 * ckAbsNum < ckDen
  -- Check 4: plateau reachability x_top(k, sig) < u_top_min(k, sig) for sig in {+1, -2}
  --   1/2 + T + 2*d_k = (TDen*dkDen + 2*TNum*dkDen + 4*dkNum*TDen) / (2*TDen*dkDen)
  let topBase : Nat := TDen * dkDen + 2 * TNum * dkDen
  let topPosNum : Nat := topBase + 4 * dkNum * TDen
  let topNegNum : Nat := topBase - 8 * dkNum * TDen
  let topDen : Nat := 2 * TDen * dkDen
  let okTopPos : Bool :=
    mkDen < mkNum && topPosNum * bkDen * mkNum < (mkNum - mkDen) * topDen * bkNum
  let okTopNeg : Bool :=
    8 * dkNum * TDen < topBase && topNegNum * bkDen * mk1Num < 2 * mk1Den * topDen * bkNum
  -- Check 5: x_pre1(k, sig) <= 1/2 => outgoing unmarked child has |h'| <= kappa
  let pre1Base : Nat := jPreStart * dkDen
  let pre1PosNum : Nat := pre1Base + 2 * dkNum * twoJ1
  let pre1NegNum : Nat := pre1Base - 4 * dkNum * twoJ1
  let pre1Den : Nat := twoJ1 * dkDen
  let okPre1Pos : Bool := 2 * pre1PosNum * bkDen <= pre1Den * bkNum
  let okPre1Neg : Bool := 4 * dkNum * twoJ1 < pre1Base && 2 * pre1NegNum * bkDen <= pre1Den * bkNum
  okPos && okMk && okDk && okCk && okBk && okXmin && okMem && okGap &&
    okTopPos && okTopNeg && okPre1Pos && okPre1Neg

private def allTiersCheck : Bool :=
  (List.range KPre).all (fun idx => tierCheck (idx + 1))

/-- Exact kernel-checked verification of all 18 pre-marked tiers (`k = 1..18`):
    parameter ranges, `m_k in (2.9, 3)`, `b_k in (1.13, B)`, `d_k <= d_0`,
    `x_{min,k} > 2/5`, exact memory-reset legality `2 * c_k >= -kappa * x_{min,k}`,
    `|2 * c_k| <= kappa`, Lemma 3 height gap `sigma * c_k > -1/10`,
    plateau reachability `x_top < u_top_min`, and `x_pre1 <= 1/2`. -/
theorem all_18_tiers_memory_and_geometry : allTiersCheck = true := by
  decide

/-- Exact kernel-checked verification of marked-state memory legality
    (`2 * c_0 >= -kappa * x_{min,mark}`), selector `p`-independence on
    `z_eff in [z_1, 1/2]`, Lemma 3 global no-wraparound (`w < 9/10` on both
    branches of `p` and `w > -1/10`), and all four two-region chord-allowance
    inequalities at `n = 73,728` and `Lambda - lambda = 2.5e-10`. -/
theorem marked_selector_and_chord_geometry :
    -- Exact definitions of a, B, and sign of g = B - 2*a < 0
    BNum * (2 * j1Val) = nVal * BDen ∧
    aNum * (4 * j0Val) = nVal * aDen ∧
    BNum * aDen < 2 * aNum * BDen ∧
    -- Marked memory legality: x_{min,mark} = (1/2 - 4*d0)/B > 2/5 and 2*c0Abs <= kappa*x_{min,mark}
    8 * d0Num < d0Den ∧
    let xmNum : Nat := (d0Den - 8 * d0Num) * BDen
    let xmDen : Nat := 2 * d0Den * BNum
    5 * xmNum > 2 * xmDen ∧
    2 * c0AbsNum * kapDen * xmDen ≤ kapNum * xmNum * c0Den ∧
    2 * c0AbsNum * kapDen ≤ kapNum * c0Den ∧
    -- Selector p-independence on z_eff in [z_1, 1/2]:
    --   z_1 + gAbs * x_{min,1} > 1/2 + kappa  and  z_1 + gAbs * x_{min,1} > 1/2 + 4 * |c_1|
    --   Here |c_1| = 115 / 100000 = max|c| across all marked and pre-marked states.
    let twoJ1 : Nat := 2 * j1Val
    4 * d0Num * twoJ1 < jPreStart * d0Den ∧
    let x1Num : Nat := (jPreStart * d0Den - 4 * d0Num * twoJ1) * BDen
    let x1Den : Nat := twoJ1 * d0Den * BNum
    2 * jPreStart * gDen * x1Den * kapDen + 2 * gAbsNum * x1Num * twoJ1 * kapDen
      > twoJ1 * gDen * x1Den * (kapDen + 2 * kapNum) ∧
    2 * jPreStart * gDen * x1Den * 100000 + 2 * gAbsNum * x1Num * twoJ1 * 100000
      > twoJ1 * gDen * x1Den * (100000 + 8 * 115) ∧
    -- Lemma 3 no-wraparound upper bound w_max < 9/10 on BOTH branches of p:
    --   Branch 1: 3/4 + (T + (5/6)*gAbs)/2 + gAbs*T < 9/10
    --             <=> 20 * (6*T + 5*gAbs + 12*gAbs*T) < 36
    20 * (6 * TNum * gDen + 5 * gAbsNum * TDen + 12 * gAbsNum * TNum) < 36 * TDen * gDen ∧
    --   Branch 2: 3/4 + max(kappa/2, 2*|c_1|) + gAbs*T < 9/10 (max = kappa/2 = 7/2000)
    --             <=> 7 + 2000 * gAbs * T < 300
    2 * 115 * 2000 ≤ 7 * 100000 ∧
    7 * gDen * TDen + 2000 * gAbsNum * TNum < 300 * gDen * TDen ∧
    -- Lemma 3 lower bound w_min > -1/10 on marked states (sig = +1 and sig = -2 at t in [0, T]):
    10 * c0AbsNum < c0Den ∧
    10 * gAbsNum * TNum < gDen * TDen ∧
    -- Four exact two-region chord-allowance inequalities at n = 73,728 and Lambda - lam = 25 / 10^11:
    let gapNum : Nat := 25
    let gapDen : Nat := 100000000000
    3 * 20 * gapDen ≤ 16 * nVal * nVal * 3 * gapNum ∧
    5 * 5 * gapDen ≤ 8 * nVal * nVal * 3 * gapNum ∧
    (3 * 1000000 + 4 * nVal) * 5 * gapDen ≤ 16 * nVal * nVal * 1000000 * 2 * gapNum ∧
    (5 * 1000000 + 2 * nVal) * 4 * gapDen ≤ 8 * nVal * nVal * 1000000 * 3 * gapNum := by
  decide

end ExactTierCertificate

end PreMarkedGeometry

#print axioms PreMarkedGeometry.premarked_surplus_identity
#print axioms PreMarkedGeometry.marked_surplus_identity
#print axioms PreMarkedGeometry.premarked_case1_cancellation
#print axioms PreMarkedGeometry.marked_case1_cancellation
#print axioms PreMarkedGeometry.carry_minus_one_z_sum
#print axioms PreMarkedGeometry.memory_reset_case1_invariance
#print axioms PreMarkedGeometry.square_defect_identity
#print axioms PreMarkedGeometry.premarked_case2_strict_positivity
#print axioms PreMarkedGeometry.marked_case2_strict_positivity
#print axioms PreMarkedGeometry.heterogeneous_case2_H3
#print axioms PreMarkedGeometry.memory_safety_case2_H2
#print axioms PreMarkedGeometry.all_18_tiers_memory_and_geometry
#print axioms PreMarkedGeometry.marked_selector_and_chord_geometry
