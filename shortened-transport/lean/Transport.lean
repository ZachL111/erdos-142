import Init

namespace Shorter.Transport

set_option autoImplicit false

/-- P(v) on a common integer scale. -/
def price (v : Int) : List Int → Int
  | [] => 0
  | b :: bs => max (b - v) 0 + price v bs

/-- Only entries strictly larger than t contribute to this sum. -/
def retained (t : Int) : List Int → Int
  | [] => 0
  | b :: bs => (if t < b then b else 0) + retained t bs

theorem one_entry (b v t : Int) (hv : 0 ≤ v) (h : v ≤ t) :
    (t - v) * (if t < b then b else 0) + v * max (b - t) 0 ≤
      t * max (b - v) 0 := by
  by_cases hb : t < b
  · rw [if_pos hb, show max (b - t) 0 = b - t by omega,
        show max (b - v) 0 = b - v by omega,
        Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v t]
    omega
  · rw [if_neg hb, show max (b - t) 0 = 0 by omega]
    simpa using Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ max (b - v) 0 by omega)

#print axioms one_entry

/-- The first comparison in equation (2), with no division. -/
theorem price_lower (bs : List Int) {v t : Int} (hv : 0 ≤ v) (h : v ≤ t) :
    (t - v) * retained t bs + v * price t bs ≤ t * price v bs := by
  induction bs with
  | nil => simp [price, retained]
  | cons b bs ih =>
    simp only [retained, price, Int.mul_add]
    have e := one_entry b v t hv h
    omega

#print axioms price_lower

/-- Keep the two error terms separate in the second comparison. -/
theorem transfer (bs : List Int) {v t z e₁ e₂ : Int} (hv : 0 ≤ v) (h : v ≤ t)
    (hc : 3*z ≤ retained t bs + e₁) (hp : 2*z ≤ price t bs + e₂) :
    (3*t-v)*z ≤ t*price v bs + (t-v)*e₁ + v*e₂ := by
  have a := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ t-v by omega)
  have b := Int.mul_le_mul_of_nonneg_left hp hv
  have c := price_lower bs hv h
  rw [Int.mul_add, Int.mul_left_comm (t-v), Int.sub_mul] at a
  rw [Int.mul_add, Int.mul_left_comm v] at b
  rw [Int.sub_mul, Int.mul_assoc]
  omega

#print axioms transfer

/-- The bounds v ≤ 1 and v ≤ .996, on any multiple of scale 100000. -/
theorem ratios (v m : Int) (hm : 0 < m) :
    0 < 99650*m ∧
    (v ≤ 100000*m → 100001 * (100001*m - v) ≥ 100001*m) ∧
    (v ≤ 99600*m → 1993 * (99650*m - v) ≥ 99650*m) := by
  omega

#print axioms ratios

/-- Numerator after clearing 256 k² from the margin in Section 1. -/
theorem margin (k : Int) (hk : 0 < k) :
    (8*k+3)*(64*k-3) - 32*k*(16*k+1) = 136*k-9 ∧ 0 < 136*k-9 := by
  constructor
  · simp only [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]
    rw [Int.mul_left_comm k 64, Int.mul_left_comm k 16]
    omega
  · omega

#print axioms margin

end Shorter.Transport
