import Init
open Std Lean.Grind

namespace HigherArity
variable {R : Type} [CommRing R]

/-- Interpolating a one-word bound and a shuffled bound. Here T is the
    total exponent and b the truncated one-word intercept. -/
theorem chord_identity (θ lam H T b D γ penalty extra : R) :
    (1-θ)*(b-3*D) + θ*((2-lam)*H-(1-lam)*T-penalty-γ*D-extra) =
    (2-(2*(1-θ)+θ*lam))*H -
      ((1-(2*(1-θ)+θ*lam))*T + (1-θ)*(T-b) + θ*(penalty+extra)) -
      (3*(1-θ)+θ*γ)*D := by
  grind

/-- At the right endpoint the exponent cost is x. -/
theorem charge (θ x s g : R) (h : θ*x = s) :
    θ*(x+g) = s+θ*g := by
  grind

/-- Linear identities for the suffix argument, with L denoting Lambda(B)
    and U denoting the common upper bound Lambda(Bmin). -/
theorem suffix_identities (L U K μ : R) :
    (2-2*μ-(1-K))-(2-L) = L+K-1-2*μ ∧
    K-2*μ-(U+K-1-2*μ) = 1-U ∧
    1+K-2*μ = (1-U)+1+(U+K-1-2*μ) := by
  constructor <;> grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- For b an upper bound on both 2 and c*lam, the partition cost is
    at most b*H. -/
theorem partition_estimate {H Hc I c lam b : R}
    (hc : 0 ≤ Hc) (hi : 0 ≤ I) (hh : H = Hc+I)
    (h2 : 2 ≤ b) (hlam : c*lam ≤ b) :
    (2-lam)*Hc + lam*H + lam*(c-1)*I ≤ b*H := by
  have e₁ := OrderedRing.mul_le_mul_of_nonneg_right h2 hc
  have e₂ := OrderedRing.mul_le_mul_of_nonneg_right hlam hi
  have e₃ : lam*H = lam*(Hc+I) := by rw [hh]
  have e₄ : b*H = b*(Hc+I) := by rw [hh]
  grind

/-- Replica and bucket elimination. lam may exceed 1.
    r represents the coefficient t/B0 on M+N. The auxiliary b bounds
    both 2 and c*lam. D denotes the unscaled relative entropy plus the
    pattern charge. Error terms may be included in eps₁, eps₂, epsH, epsB. -/
theorem replica_elimination
    {X G d s t c lam b r ν H Hc I C M N D eps₁ eps₂ epsH epsB : R}
    (hd : 0 ≤ d) (hc : 0 ≤ Hc) (hi : 0 ≤ I) (hh : H = Hc+I)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hlam : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hr : r ≤ 1) (hlr : lam*r ≤ 1)
    (hb : 2 ≤ b) (hbc : c*lam ≤ b) (hs : lam*t+b*ν ≤ 2*s)
    (first : s*d-Hc ≤ G+eps₁)
    (second : s*d-H+C+N ≤ G+eps₂)
    (entropy : H ≤ ν*d+epsH)
    (bucket : X ≤ c*D+t*d+(c-1)*I+C+r*(M+N)+epsB) :
    lam*X ≤ 2*G+M+lam*c*D+(2-lam)*eps₁+lam*eps₂+b*epsH+lam*epsB := by
  have hlam' : 0 ≤ 2-lam := by grind
  have hb' : 0 ≤ b := by grind
  have w₁ := OrderedRing.mul_le_mul_of_nonneg_left first hlam'
  have w₂ := OrderedRing.mul_le_mul_of_nonneg_left second hlam
  have w₃ := OrderedRing.mul_le_mul_of_nonneg_left bucket hlam
  have w₄ := OrderedRing.mul_le_mul_of_nonneg_left entropy hb'
  have w₅ := OrderedRing.mul_le_mul_of_nonneg_right hs hd
  have w₆ := OrderedRing.mul_le_mul_of_nonneg_right hlr hm
  have rat : lam*r ≤ lam := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hr hlam
    grind
  have w₇ := OrderedRing.mul_le_mul_of_nonneg_right rat hn
  have cost := partition_estimate hc hi hh hb hbc
  grind

/-- A negative discriminant test in the convex case.
    The strict inequality in the hypothesis is the test 4*a*c-b^2 > 0. -/
theorem interior_certificate {a b c x : R}
    (ha : 0 < a) (h : b*b < 4*a*c) :
    0 < (a*x+b)*x+c := by
  have square : 0 ≤ (2*a*x+b)*(2*a*x+b) := by
    by_cases hp : 0 ≤ 2*a*x+b
    · have := OrderedRing.mul_le_mul_of_nonneg_left hp hp
      grind
    · have hm : 0 ≤ -(2*a*x+b) := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left hm hm
      grind
  by_cases hq : (a*x+b)*x+c ≤ 0
  · have h4a : 0 ≤ 4*a := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hq h4a
    grind
  · grind

#print axioms chord_identity
#print axioms charge
#print axioms suffix_identities
#print axioms partition_estimate
#print axioms replica_elimination
#print axioms interior_certificate
end HigherArity

namespace HigherArity
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Positive endpoint values and the four alternatives checked in
    Parameters.quadratic suffice on the whole closed unit interval. -/
theorem quadratic_positive {a b c x : R}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hl : 0 < c) (hr : 0 < a+b+c)
    (h : a ≤ 0 ∨ 0 ≤ b ∨ 2*a+b ≤ 0 ∨ b*b < 4*a*c) :
    0 < (a*x+b)*x+c := by
  have h1 : 0 ≤ 1-x := by grind
  by_cases ha : a ≤ 0
  · have hna : 0 ≤ -a := by grind
    have ht := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hna hx) h1
    have hlin := OrderedRing.mul_nonneg (show 0 ≤ c by grind) h1
    by_cases hpos : 0 < x
    · have := OrderedRing.mul_pos hr hpos
      grind
    · have hx0 : x = 0 := by grind
      rw [hx0]
      grind
  · have hpos : 0 < a := by grind
    have ha' : 0 ≤ a := by grind
    rcases h with h|h|h|h
    · contradiction
    · have hp := OrderedRing.mul_nonneg ha' hx
      have := OrderedRing.mul_nonneg (show 0 ≤ a*x+b by grind) hx
      grind
    · have hp := OrderedRing.mul_le_mul_of_nonneg_left hx' ha'
      have := OrderedRing.mul_nonneg (show 0 ≤ -(a*(x+1)+b) by grind) h1
      grind
    · exact interior_certificate hpos h

#print axioms quadratic_positive
end HigherArity
