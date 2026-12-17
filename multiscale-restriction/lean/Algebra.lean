import Init

/-!
Selected algebra from the multiscale argument. All quantities are
abstract scalars. In particular entropy and tensor estimates enter as
hypotheses, without any probabilistic or analytic assumptions in Lean.
-/

open Std Lean.Grind

namespace Multiscale

variable {R : Type} [CommRing R]

/-- The high intercept at the one-word estimate after the complementary
    symbols and the unordered index record have been paid for. Rtot and
    Ctot sum B and C only over high slots with 3*C > 2*B. -/
theorem cover_charge (T J Rtot Ctot z D ep : R) :
    3*(z-D-ep-(Rtot-Ctot))-(T-J-Rtot) =
    J-(T-3*z)+(3*Ctot-2*Rtot)-3*ep-3*D := by
  grind

/-- The two coefficients on the global deficit and the extra high cover. -/
theorem cover_coefficients (K L μ : R) :
    (1+K-2*μ)-(2-L) = L+K-1-2*μ ∧
    (L+K-1-2*μ)+(1-K) = L-2*μ := by
  constructor <;> grind

/-- The information and divergence terms in the weighted return. The
    entropy is H and U is the mean of log_L(rho) under the marginal. -/
theorem weighted_return (L G H U : R) :
    2*H-((2-L)*H-G*(-H-U)) = (L-G)*H-G*U := by
  grind

/-- The coefficients in the blend, with denominators cleared. -/
theorem blend_identities {K T a b c l z w₀ w₁ w₂ : R}
    (hK : K = w₀+w₁*a+w₂*b) (hw : w₀+w₁+w₂ = 1)
    (hT : w₁*(1-a) = T-(1-b)*w₂)
    (hg : 3*T = 1-c*z*w₂)
    (hl : (3*l+(2*c-3)*z)*w₂ = 3*l-1) :
    1-K = T ∧ 3*(1-K)+c*w₂*z = 1 ∧
    3*(2*(1-K)+(1-w₂)*l+w₂*z) = 3 := by
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- r is half the largest scale, x is A minus the perturbation,
    b is the last high scale of this slot and s is the primary scale. -/
theorem restriction_charge {s b first r ν x : R}
    (ha : ν < first-r) (hs : first ≤ s) (hb : b ≤ r+r) :
    ν < r+s-b ∧ (x+s)-(r+s-b) = x+b-r := by
  grind

/-- The loss under a channel is at most twice its mutual information
    including at G = L = 1. -/
theorem channel_loss {G L I : R} (h : G ≤ L) (hi : 0 ≤ I) :
    (2-L+G)*I ≤ 2*I := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h hi
  grind

/-- Variational bound plus averaged physical pairing give the inequality
    directly before applying the global coverage estimate. The symbols
    P and J denote respectively the mean of the low penalties (excluding
    the term (1-L)*J) and the mean low total exponent. H is the high
    insertion gain after the squared-norm charge. -/
theorem assembly {K L μ G Δ J P X z e g u w H D target err₁ err₂ : R}
    (chain : X = Δ-e-u-g)
    (variational : 2*z+(2-2*μ)*Δ ≤ target+err₁)
    (pairing :
       -2*z-g+H-e+(2-L)*(J-X)-G*w ≤
       (1-L)*J+P+(1-K)*(Δ-D)+err₂) :
    H+J-P+(L+K-1-2*μ)*Δ+(1-K)*D+
      (1-L)*(e+g)+(2-L)*u-G*w ≤ target+err₁+err₂ := by
  have sub : (2-L)*(J-X) = (2-L)*(J-(Δ-e-u-g)) := by rw [chain]
  grind

/-- Using the two predictability inequalities. The errors on g,u,d,p
    are retained. P denotes the upper bound for information leakage
    before its error. -/
theorem predictability {L G e g u w d P eg eu ed ep : R}
    (hl : L ≤ 1) (hg : 0 ≤ G)
    (gmin : -eg ≤ g) (umin : -eu ≤ u)
    (total : d-ed ≤ e+u+w) (leak : w ≤ P+ep) :
    (1-L)*d-(1-L+G)*P ≤
    (1-L)*(e+g)+(2-L)*u-G*w + (1-L)*(eg+ed)+eu+(1-L+G)*ep := by
  have h1 : 0 ≤ 1-L := by grind
  have h2 : 0 ≤ 1-L+G := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left total h1
  have := OrderedRing.mul_le_mul_of_nonneg_left gmin h1
  have := OrderedRing.mul_le_mul_of_nonneg_left leak h2
  grind

/-- Sufficient for proving positivity of an affine function along an
    edge from its endpoints. -/
theorem edge_bound {x y a b : R}
    (ha : 0 ≤ a) (hb : a ≤ 1) (hx : b ≤ x) (hy : b ≤ y) :
    b ≤ (1-a)*x+a*y := by
  have hn : 0 ≤ 1-a := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hx hn
  have := OrderedRing.mul_le_mul_of_nonneg_left hy ha
  grind

/-- Once coverage vanishes and B is past the common pivot, use the
    upper edge of the g strip. The slope in the result is the tail test. -/
theorem low_tail {B B₀ b s K σ cap g slope : R}
    (hg : g ≤ cap+σ*(B-B₀)) (hk : 0 ≤ K) :
    (1-K*σ-slope)*B + K*(σ*B₀-cap)+slope*b-s ≤
      B-s-K*g-slope*(B-b) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hg hk
  grind

variable [DecidableLE R]

def pos (x : R) : R := if 0 ≤ x then x else 0

/-- The insertion decision and the two hinges used in the derivative
    sweep. The cutoff excess is r and the gain at a success is h. -/
theorem cutoff_sweep {x d r h l : R}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hh : h = l*r) :
    (if d ≤ x+r then h-l*pos (d-x) else 0) = pos (h-l*pos (d-x)) ∧
    pos (h-l*pos (d-x)) = h-l*pos (d-x)+l*pos (d-x-r) := by
  have hp : 0 ≤ h := by rw [hh]; exact OrderedRing.mul_nonneg hl hr
  have pos_eq (a : R) (ha : 0 ≤ a) : pos a = a := if_pos ha
  have pos_zero (a : R) (ha : a ≤ 0) : pos a = 0 := by
    unfold pos
    split <;> grind
  by_cases hx : 0 ≤ d-x
  · rw [pos_eq _ hx]
    by_cases hc : d ≤ x+r
    · have hsub : d-x ≤ r := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left hsub hl
      have hpay : 0 ≤ h-l*(d-x) := by grind
      have hend : d-x-r ≤ 0 := by grind
      rw [if_pos hc, pos_eq _ hpay, pos_zero _ hend]
      grind
    · have hsub : r ≤ d-x := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left hsub hl
      have hpay : h-l*(d-x) ≤ 0 := by grind
      have hend : 0 ≤ d-x-r := by grind
      rw [if_neg hc, pos_zero _ hpay, pos_eq _ hend]
      grind
  · have hstart : d-x ≤ 0 := by grind
    have hend : d-x-r ≤ 0 := by grind
    have hc : d ≤ x+r := by grind
    have hpay : h-l*0 = h := by grind
    rw [pos_zero _ hstart, pos_zero _ hend, if_pos hc, hpay, pos_eq _ hp]
    grind

/-- Moving both the success gain and the leakage threshold down by at
    most eps costs at most (1+l)*eps, uniformly in d. -/
theorem high_stability {h h' x x' l d eps : R}
    (he : 0 ≤ eps) (hl : 0 ≤ l) (hh : h-eps ≤ h') (hx : x-eps ≤ x') :
    pos (h-l*pos (d-x)) ≤ pos (h'-l*pos (d-x'))+(1+l)*eps := by
  have aux (a b t : R) (ht : 0 ≤ t) (hab : a ≤ b+t) :
      pos a ≤ pos b+t := by
    unfold pos
    split <;> split <;> grind
  have h₁ := aux (d-x') (d-x) eps he (by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ hl
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 1+l by grind) he
  exact aux _ _ _ h₃ (by grind)

/-- On the entire tail beyond the cap intersection the coverage term
    vanishes. Be and B₀ denote B_end and B_min. -/
theorem no_tail_coverage {A σ cap B B₀ Be g : R}
    (hs : 3*σ ≤ 2) (hb : Be ≤ B) (hg : g ≤ cap+σ*(B-B₀))
    (intersection : 3*A+3*(cap+σ*(Be-B₀)) = 2*Be) :
    pos (3*A+3*g-2*B) = 0 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hs (show 0 ≤ B-Be by grind)
  have hz : 3*A+3*g-2*B ≤ 0 := by grind
  unfold pos
  split <;> grind

#print axioms high_stability
#print axioms no_tail_coverage
#print axioms cover_charge
#print axioms cover_coefficients
#print axioms weighted_return
#print axioms blend_identities
#print axioms restriction_charge
#print axioms channel_loss
#print axioms assembly
#print axioms predictability
#print axioms edge_bound
#print axioms low_tail
#print axioms cutoff_sweep

end Multiscale
