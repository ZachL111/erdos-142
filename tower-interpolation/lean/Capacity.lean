import Init

/-! The two-colour comparison uses a cone of increasing nonnegative
    vectors. The inequalities below handle its action and gap balancing. -/

open Std Lean.Grind
namespace TowerCapacity
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 1000000

theorem cone_comparison {l h m p m' p' : R}
    (hl : 0 ≤ l) (hh : l ≤ h) (hm : m ≤ m') (hp : p ≤ p') :
    (m-p)*l + p*h ≤ (m'-p')*l + p'*h := by
  have hd : 0 ≤ h-l := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hm hl
  have := OrderedRing.mul_le_mul_of_nonneg_left hp hd
  grind

omit [LawfulOrderLT R] in
/-- If the two ratios attached to separated runs are ordered, moving a
    step from the longer to the shorter one improves the product. -/
theorem balance {a b x y r s : R} (ha : 0 < a) (hb : 0 < b)
    (hx : x = a*r) (hy : y = b*s) (hrs : s < r) :
    a*y < x*b := by
  have h := OrderedRing.mul_lt_mul_of_pos_left hrs ha
  have := OrderedRing.mul_lt_mul_of_pos_left h hb
  have he : a * (b * s) = b * (a * s) := by grind
  rw [hx, hy, he, CommSemiring.mul_comm (a*r) b]
  exact this

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- For a row (p,q), the rank one reset with both rows equal to
    (p,q) sends an intervening matrix to its scalar gap factor times
    the reset. Here z is either entry of the final row. -/
theorem rank_one {a b c d p q z : R} :
    (p*a + q*c)*z + (p*b + q*d)*z =
    (p*(a+b) + q*(c+d))*z := by grind

theorem mass_rows :
    let a : Rat := -5/12
    let u : Rat := 7/12
    let c : Rat := 97/150
    let e : Rat := -1/6
    (u-a = 1) ∧ (-2*a-e = 1) ∧ (-2*a = 5/6) ∧
    (-a/2 = 5/24) ∧ (u/2+(-2*a-c)/4 = 203/600) ∧
    (-a/2-e/4 = 1/4) ∧ (u/2+(-2*a)/4 = 1/2) ∧
    (1/2+(5/6-c)/4 = 41/75) := by decide +kernel

theorem gap_recurrence :
    let t : Rat := 5/24+1/2
    let d : Rat := (5/24)*(1/2)-(203/600)*(1/4)
    let b : Rat := (1/4)*(41/75)+(1/2)*(3/4)
    let c : Rat := t*b-d*(3/4)
    (t=17/24) ∧ (d=47/2400) ∧ (t^2-4*d=152425/360000) ∧
    (b=307/600) ∧ (c=2003/5760) ∧
    (b/(3/4)=307/450) ∧ (c/b<b/(3/4)) ∧
    (b*c^2 < (3/4)^3*(307/450)^5) ∧
    ((3/4)^3*(307/450)^5 < (1/16 : Rat)) := by decide +kernel

end TowerCapacity
open TowerCapacity
#print axioms cone_comparison
#print axioms balance
#print axioms rank_one
#print axioms mass_rows
#print axioms gap_recurrence
