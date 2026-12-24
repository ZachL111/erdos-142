import Init

/- Integer homogeneous coordinates for the lower-bound rules.
A positive denominator is implicit, common to the three coordinates.
An atom records the values of any signed affine form at the vertices. -/

namespace Sampling

set_option autoImplicit false

structure Triple where
  x : Int
  y : Int
  z : Int

def Dot (w a : Triple) : Int :=
  w.x*a.x + w.y*a.y + w.z*a.z

def Sum (a : Triple) : Int := a.x + a.y + a.z

def InCone (w : Triple) : Prop :=
  0 ≤ w.x ∧ 0 ≤ w.y ∧ 0 ≤ w.z ∧ 0 < Sum w

def Positive (v : Triple) : Prop :=
  0 < v.x ∧ 0 < v.y ∧ 0 < v.z

def Plus (v u : Triple) : Triple :=
  ⟨v.x+u.x, v.y+u.y, v.z+u.z⟩

def Times (n : Nat) (v : Triple) : Triple :=
  ⟨n*v.x, n*v.y, n*v.z⟩

def Lesser (v u : Triple) : Triple :=
  ⟨min v.x u.x, min v.y u.y, min v.z u.z⟩

def Choose (v u : Triple) : Triple :=
  if Sum v ≥ Sum u then v else u

theorem monotone (w a b : Triple) (hw : InCone w)
    (hx : a.x ≤ b.x) (hy : a.y ≤ b.y) (hz : a.z ≤ b.z) :
    Dot w a ≤ Dot w b := by
  obtain ⟨sx, sy, sz, _⟩ := hw
  exact Int.add_le_add (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left hx sx)
    (Int.mul_le_mul_of_nonneg_left hy sy))
    (Int.mul_le_mul_of_nonneg_left hz sz)

#print axioms monotone

theorem dot_positive (w a : Triple) (hw : InCone w) (ha : Positive a) :
    0 < Dot w a := by
  obtain ⟨ax, ay, az⟩ := ha
  have hm := monotone w ⟨1, 1, 1⟩ a hw
    (show 1 ≤ a.x by omega) (show 1 ≤ a.y by omega)
    (show 1 ≤ a.z by omega)
  have hs : 0 < Sum w := hw.2.2.2
  simp only [Dot, Int.mul_one] at hm
  unfold Sum at hs
  unfold Dot
  omega

#print axioms dot_positive

theorem dot_plus (w a b : Triple) : Dot w (Plus a b) = Dot w a + Dot w b := by
  simp only [Dot, Plus, Int.mul_add]
  omega

#print axioms dot_plus

theorem dot_times (n : Nat) (w a : Triple) : Dot w (Times n a) = n * Dot w a := by
  simp only [Dot, Times, Int.mul_add]
  rw [Int.mul_left_comm w.x, Int.mul_left_comm w.y,
      Int.mul_left_comm w.z]

#print axioms dot_times

theorem dot_lesser (w a b : Triple) (hw : InCone w) :
    Dot w (Lesser a b) ≤ min (Dot w a) (Dot w b) := by
  apply Int.le_min.mpr
  constructor
  · apply monotone w _ _ hw <;> simp only [Lesser] <;> omega
  · apply monotone w _ _ hw <;> simp only [Lesser] <;> omega

#print axioms dot_lesser

theorem dot_choose (w a b : Triple) :
    Dot w (Choose a b) ≤ max (Dot w a) (Dot w b) := by
  unfold Choose
  split <;> omega

#print axioms dot_choose

inductive Formula where
  | atom (v : Triple)
  | add (u v : Formula)
  | scale (n : Nat) (u : Formula)
  | small (u v : Formula)
  | large (u v : Formula)

namespace Formula

def value (w : Triple) : Formula → Int
  | atom a => Dot w a
  | add a b => value w a + value w b
  | scale n a => n * value w a
  | small a b => min (value w a) (value w b)
  | large a b => max (value w a) (value w b)

def bound : Formula → Triple
  | atom a => a
  | add a b => Plus a.bound b.bound
  | scale n a => Times n a.bound
  | small a b => Lesser a.bound b.bound
  | large a b => Choose a.bound b.bound

theorem lower (e : Formula) (w : Triple) (hw : InCone w) :
    Dot w e.bound ≤ value w e := by
  induction e with
  | atom => exact Int.le_refl _
  | add a b ha hb =>
    simp only [bound, value, dot_plus]
    exact Int.add_le_add ha hb
  | scale n a ha =>
    simp only [bound, value, dot_times]
    exact Int.mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg _)
  | small a b ha hb =>
    have h := dot_lesser w a.bound b.bound hw
    simp only [bound, value]
    omega
  | large a b ha hb =>
    have h := dot_choose w a.bound b.bound
    simp only [bound, value]
    omega

#print axioms lower

def Certified (e : Formula) : Prop :=
  ∀ w, InCone w → 0 < value w e

theorem leaf (e : Formula) (he : Positive e.bound) : Certified e := by
  intro w hw
  exact Int.lt_of_lt_of_le (dot_positive w _ hw he) (lower e w hw)

#print axioms leaf

def change (f : Triple → Triple) : Formula → Formula
  | atom v => atom (f v)
  | add a b => add (change f a) (change f b)
  | scale n a => scale n (change f a)
  | small a b => small (change f a) (change f b)
  | large a b => large (change f a) (change f b)

theorem transport (f : Triple → Triple) (u w : Triple)
    (h : ∀ a, Dot u (f a) = Dot w a) (e : Formula) :
    value u (change f e) = value w e := by
  induction e <;> simp_all only [value, change]

#print axioms transport

theorem transport_two (f : Triple → Triple) (u w : Triple)
    (h : ∀ a, Dot u (f a) = 2 * Dot w a) (e : Formula) :
    value u (change f e) = 2 * value w e := by
  induction e with
  | atom a => exact h a
  | add a b ha hb => simp only [value, change, ha, hb, Int.mul_add]
  | scale n a ha =>
    simp only [value, change, ha]
    exact Int.mul_left_comm _ _ _
  | small a b ha hb => simp only [value, change, ha, hb]; omega
  | large a b ha hb => simp only [value, change, ha, hb]; omega

#print axioms transport_two

/-- For bisection name the selected edge x,y. The two new coordinate
lists share the doubled denominator of the parent coordinates. -/
def keepX (a : Triple) : Triple :=
  ⟨2*a.x, a.x+a.y, 2*a.z⟩

def keepY (a : Triple) : Triple :=
  ⟨a.x+a.y, 2*a.y, 2*a.z⟩

theorem bisect (e : Formula) (hx : Certified (change keepX e))
    (hy : Certified (change keepY e)) : Certified e := by
  intro w hw
  unfold InCone Sum at hw
  by_cases h : w.y ≤ w.x
  · let u : Triple := ⟨w.x-w.y, 2*w.y, w.z⟩
    have hu : InCone u := by simp only [InCone, Sum, u]; omega
    have hd : ∀ a, Dot u (keepX a) = 2 * Dot w a := by
      intro a
      simp only [Dot, keepX, u, Int.mul_add, Int.sub_mul, Int.mul_assoc]
      rw [Int.mul_left_comm w.x 2, Int.mul_left_comm w.y 2,
          Int.mul_left_comm w.z 2]
      omega
    have hp := hx u hu
    rw [transport_two keepX u w hd] at hp
    omega
  · let u : Triple := ⟨2*w.x, w.y-w.x, w.z⟩
    have hu : InCone u := by simp only [InCone, Sum, u]; omega
    have hd : ∀ a, Dot u (keepY a) = 2 * Dot w a := by
      intro a
      simp only [Dot, keepY, u, Int.mul_add, Int.sub_mul, Int.mul_assoc]
      rw [Int.mul_left_comm w.y 2, Int.mul_left_comm w.x 2,
          Int.mul_left_comm w.z 2]
      omega
    have hp := hy u hu
    rw [transport_two keepY u w hd] at hp
    omega

#print axioms bisect

end Formula
end Sampling
