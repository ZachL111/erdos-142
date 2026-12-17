import Init

/-! Scalar estimates for Mixed moments and three-term progressions.
The coefficient identities and all numerical signs are checked in
Parameters.lean. -/

open Std Lean.Grind
namespace MixedMoments

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The baseline covers the target. The flag credit p is at least the
missing baseline q. The coefficient a on the tail hinge u dominates
the loss coefficient b on the smaller hinge v. -/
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
    (hg : 0 ≤ g)
    (cap : 10000000*(g-4312506) ≤ 5000001*(B-72749994))
    (hd : 0 ≤ D) (hd' : 154125000 + 3*g - 2*B ≤ D)
    (hm : m = 0 ∨ 100000*m = 42814*B - 100000*34505400)
    (hc : c = 0 ∨ c = B-77062500)
    (hw : w = 0 ∨ 100000*w = 29778*B - 100000*34505400)
    (hv : v = 0 ∨ v = 77062500+g-B) :
    3272955315142010046780000000000000*60000306 <
    3249218543354170861470622800000000*B - 3298035345149970426428136000000000*17252700
      - 3042984003001489099336435545900000*g + 1648698532025940130958557806439493*D
      - 966583564671125031859275432000000*m - 843949589000503429790354400000000*c
      - 222829986534427046940000000000000*w + 48145172685738967788133800000000*59937500
      - 48145172685738967788133800000000*v := by
  grind

#print axioms high_gain
#print axioms low_gain
end MixedMoments
