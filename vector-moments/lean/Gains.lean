import Init

/-! Scalar estimates for Vector moments and three-term progressions.
The coefficient identities and all numerical signs are checked in
Parameters.lean. -/

open Std Lean.Grind
namespace VectorMoments

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The predictor term has slopes a, b, c, e. Here x,y,z,w are
the distances travelled in those intervals. Once x reaches f, the two
decreases cannot cost more than the total decrease at u,v. -/
theorem predictor {a b c e x y z w f u v : R}
    (ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : y ≤ u) (hz : z ≤ v) (hw : 0 ≤ w)
    (cases : (y = 0 ∧ z = 0) ∨ x = f)
    (total : 0 ≤ a*f+b*u+c*v) : 0 ≤ a*x+b*y+c*z+e*w := by
  have ax := OrderedRing.mul_le_mul_of_nonneg_left hx ha
  have ew := OrderedRing.mul_le_mul_of_nonneg_left hw he
  have byu := OrderedRing.mul_le_mul_of_nonneg_left hb (show 0 ≤ u-y by grind)
  have czv := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ v-z by grind)
  rcases cases with ⟨rfl,rfl⟩ | rfl <;>
  grind

/-- Take p as the nonnegative predictor contribution and q = 0.
The coefficient a on the tail hinge u dominates the loss coefficient b
on the smaller hinge v. The term y*d allows an extra nonnegative gain. -/
theorem high_gain {base target p q a b u v D d y z : R}
    (h : target < base) (hf : q ≤ p)
    (hb : 0 ≤ b) (ha : b ≤ a) (hv : 0 ≤ v) (hu : v ≤ u)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    target < base+p-q+a*u-b*v+y*d+z*D := by
  have av := OrderedRing.mul_le_mul_of_nonneg_left ha hv
  have au := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0 ≤ a by grind)
  have yd := OrderedRing.mul_le_mul_of_nonneg_left hd hy
  have zD := OrderedRing.mul_le_mul_of_nonneg_left hD hz
  grind

/-- Inputs are in units of 1/30000000. The four losses m,c,w,v
are the positive parts of lm B-2s, B-P, lw B-2s, P+g-B.
It suffices that they take either of the two affine branches.
For the cover D the two affine lower bounds suffice. -/
theorem low_gain {B g D m c w v : R}
    (hB : 72719994 ≤ B) (hg : 0 ≤ g)
    (cap : 10000000*(g-4320006) ≤ 5000001*(B-72719994))
    (hd : 0 ≤ D) (hd' : 154080000 + 3*g - 2*B ≤ D)
    (hm : m = 0 ∨ 10000000*m = 4487455*B - 10000000*34571400)
    (hc : c = 0 ∨ c = B-77040000)
    (hw : w = 0 ∨ 10000000*w = 2982342*B - 10000000*34571400)
    (hv : v = 0 ∨ v = 77040000+g-B) :
    77370437458154889225846993457961550000000000000000000*60000306 <
    75896862612421044058396018471769997564010000000000000*B - 77380392918344559978923577257351827222020000000000000*17285700
      - 69499723229510173268691825590080414868046647688000000*g + 39056098615044927814640063528063811187801047622299221*D
      - 20921998800332769789456791635144090829707899702000000*m - 19023697841017502734252809088003259422340000000000000*c
      - 10242120400018605585107748446254875000000000000000000*w + 2215339998695603127714754378982467264995000000000000*59920000
      - 2215339998695603127714754378982467264995000000000000*v := by
  grind

#print axioms predictor
#print axioms high_gain
#print axioms low_gain
end VectorMoments
