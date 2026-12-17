import Init

/-! Exponent deductions for Vector moments and three-term progressions.
The algebraic variables denote unscaled exponents. -/

open Std Lean.Grind
namespace VectorMoments

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The partition with e distinct ranks among q draws pays at least
the full exponent if the length exponent x is at least b. -/
theorem flag_power {q e x b : R} (he : e ≤ q) (hb : b ≤ x) :
    (e-q)*x-e*b ≤ -q*b := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hb (show 0 ≤ q-e by grind)
  grind

/-- Slope of the per-letter penalty in the repeated-list argument. -/
theorem repeated {h x v a t k : R}
    (hk : k ≤ 2) (hv : t ≤ v)
    (ht : h = k*(x-t)) (ha : a = h-k*(x-v)) :
    a ≤ 2*(v-t) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hk (show 0 ≤ v-t by grind)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The two contributions of a low word inside a bin sum to Λ. -/
theorem low_weight {r g l t x : R} (hl : l = r+g) :
    r*(t-x)+g*(t-x) = l*(t-x) := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The raw mixed inequality after the entropy substitutions, with
denominators cleared. The variables b,i,k are T_J,T_I,T_K, u is
the first interpolation loss, h is the high baseline sum, v the
high excess sum, c the sum of the low costs, and g the entropy slack.
The variable e is the extra skip saving and y is the omitted information. -/
theorem normalize {b i k l u r h v c g d y z a x e : R}
    (hi : i = 3*z+a-b-k) (hx : x = a-g-d-y) :
    3*(b-c+l*x+y+e-u*a+(1-r)*h-(2*z+2*a-g))+2*r*(i-v) =
    3*(b-c)-2*r*b+(3*(l-u)-4*r)*a+3*(1-l)*g-3*l*d+3*(1-l)*y+3*e
      +3*(1-r)*(h-2*z-2*a)-2*r*(k+v) := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Cell displacements use the smaller of b and d. The two positive
parts e and f and the corresponding center score z give the net gain. -/
theorem tail_cells {v b d z e f a : R}
    (h : (a = b ∧ e = d-b ∧ f = 0) ∨ (a = d ∧ e = 0 ∧ f = b-d))
    (hz : 3*z = 2*(v-b)+e) :
    3*(2*v-b-a-2*z) = 2*(v-d)+f := by grind

/-- Loss in the tail baseline at a high slot. -/
theorem tail_hinge {D g p b x : R}
    (hg : 0 ≤ g) (hd : 0 ≤ D) (hc : 2*p+3*g-2*b ≤ D)
    (hx : x = 0 ∨ x = p-b+g) : 2*x ≤ D := by grind

/-- A skipped slot saves d in place of the usual a, with threshold X. -/
theorem skip_extra {d X a : R} (ha : a ≤ X) (hd : X ≤ d) :
    a + (d-X) ≤ d ∧ 0 ≤ d-X := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Balance of the three column terms with an extra gain E on
the two projected terms. Here x is the product of depth and trace cost. -/
theorem column_balance {v l a x c g E : R}
    (h0 : l*x = c*v) (h1 : v = l*a-x+E) (h2 : v = g-(2-l)*a+E) :
    (2*l+c*(2-l))*v = l*(l*g+2*E) := by grind

#print axioms skip_extra
#print axioms column_balance
#print axioms flag_power
#print axioms repeated
#print axioms low_weight
#print axioms normalize
#print axioms tail_cells
#print axioms tail_hinge
end VectorMoments
