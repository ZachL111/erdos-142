import Init

/-! Exponent deductions for Conditional columns and three-term progressions.
The algebraic variables denote unscaled exponents. -/

open Std Lean.Grind
namespace ConditionalColumns

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Loss in the tail baseline at a high slot. -/
theorem tail_hinge {D g p b x : R}
    (hg : 0 ≤ g) (hd : 0 ≤ D) (hc : 2*p+3*g-2*b ≤ D)
    (hx : x = 0 ∨ x = p-b+g) : 2*x ≤ D := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Balance of the three column terms with an extra gain E on
the two projected terms. Here x is the product of depth and trace cost. -/
theorem column_balance {v l a x c g E : R}
    (h0 : l*x = c*v) (h1 : v = l*a-x+E) (h2 : v = g-(2-l)*a+E) :
    (2*l+c*(2-l))*v = l*(l*g+2*E) := by grind

/-- Combined erasure inequality after summing over selected letters.
B, C and t now denote the three sums, h the record entropy. -/
theorem erasure {B C t h error cost : R}
    (he : B-t ≤ 2*h+cost) (hh : h ≤ B-C+error) :
    2*C-B-t ≤ 2*error+cost := by grind

/-- Pointwise excess before taking positive parts. -/
theorem clipping {B b C t A r s n : R}
    (hB : b ≤ B) (hs : 1 ≤ 2*s) (ha : b+t ≤ 2*A)
    (hn : A-r ≤ n) :
    2*((C-r)-(n+s*(B-b))) ≤ 2*C-B-t := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hs (show 0 ≤ B-b by grind)
  grind

/-- The tangent inequality after clearing 2 P x. -/
theorem tangent {l j x : R} (hl : 0 ≤ l) :
    2*l*j*x-l*j*j ≤ l*x*x := by
  have hs : 0 ≤ (x-j)*(x-j) := by
    rcases (show j ≤ x ∨ x ≤ j from le_total) with h | h
    · have := OrderedRing.mul_le_mul_of_nonneg_left
        (show 0 ≤ x-j by grind) (show 0 ≤ x-j by grind)
      grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left
        (show 0 ≤ j-x by grind) (show 0 ≤ j-x by grind)
      grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hs hl
  grind

/-- A bound on total weighted conditional entropy improves the
common intercept for every conditional law on the support. -/
theorem restricted {b h t intercept score d u : R}
    (hh : u ≤ h) (hc : t-intercept+b-u ≤ score) (hz : d = b-h) :
    t-(intercept-d) ≤ score := by grind

/-- Price of the suffix argument, with a nonnegative residual on g. -/
theorem suffix {d g y z D a b e : R} (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hb : a*e ≤ b) (hz : D-e*(g+d+y) ≤ z) :
    a*(D-e*(d+y)) ≤ a*z+b*g := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hb hg
  have := OrderedRing.mul_le_mul_of_nonneg_left hz ha
  grind

#print axioms erasure
#print axioms clipping
#print axioms tangent
#print axioms restricted
#print axioms suffix
#print axioms column_balance
#print axioms tail_hinge
end ConditionalColumns
