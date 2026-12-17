import Init

/-! Algebraic steps for a positive residual comparison.
    The analytic estimates are inputs to these implications. -/

open Std Lean.Grind
namespace TowerInterpolation
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxHeartbeats 1000000

/-- The upper bound on the multiplied profile enters with a positive
    rate increment. h and p bound the two sources of surplus. -/
theorem residual {l m f y u rf ry h p : R} (hl : l ≤ m) (hf : f ≤ u)
    (ha : l*f + h + p ≤ rf) (hb : (m-l)*u + m*y ≤ h+p+ry) :
    m*(f+y) ≤ rf+ry := by
  have hh : 0 ≤ m-l := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hf hh
  grind

/-- Interpolate after the affine part of the surplus has been removed. -/
theorem concave_step {q a b x y z : R} (hl : 0 ≤ q) (hu : q ≤ 1)
    (h0 : x ≤ a) (h1 : y ≤ b) (hs : (1-q)*a + q*b ≤ z) :
    (1-q)*x + q*y ≤ z := by
  have hh : 0 ≤ 1-q := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left h0 hh
  have := OrderedRing.mul_le_mul_of_nonneg_left h1 hl
  grind

/-- Iterate an order preserving transfer from an initial majorant.
    The volumes can be scaled by six so that the initial function is two. -/
theorem iterate_bound {ι : Type} (T : (ι → R) → ι → R) (m : R)
    (f : ι → R) (v : Nat → ι → R)
    (mono : ∀ a b : ι → R, (∀ i, a i ≤ b i) → ∀ i, T a i ≤ T b i)
    (major : ∀ i, f i ≤ v 0 i)
    (step : ∀ n i, T (v n) i = v (n+1) i)
    (scale : ∀ (n : Nat) i, T (fun j => m^n * f j) i = m^n * T f i)
    (cert : ∀ i, m * f i ≤ T f i)
    (hp : ∀ n : Nat, 0 ≤ m^n) :
    ∀ n : Nat, ∀ i, m^n * f i ≤ v n i := by
  intro n
  induction n with
  | zero =>
      intro i
      have := major i
      grind
  | succ n ih =>
      intro i
      have h := mono (fun j => m^n * f j) (v n) ih i
      rw [scale n i, step n i] at h
      have hh := OrderedRing.mul_le_mul_of_nonneg_left (cert i) (hp n)
      rw [Semiring.pow_succ]

      grind

/-- A trapezoidal sum with eight equal subdivisions retains 63/64 of
    the integral of the unit quadratic. Both sides are multiplied by
    6 * 64 * 8^3. -/
theorem eighths :
    6 * 64 * (1*7+2*6+3*5+4*4+5*3+6*2+7*1) = 63 * 8^3 := by decide +kernel

theorem gains :
    let l : Rat := 58051852769/100000000000
    let k : Rat := 743/100000
    let beta : Rat := 98304/82808
    let u : Rat := 6/10000000
    (449/1000 - (11/100)*k/2 - (15/100)*k^2/4 - (1/100)*k^3/8 > 2*l*(386/1000)) ∧
    (146711/1000000 + 2*(8579/1000000)/3 > 4*l*(656/10000)) ∧
    (u+k*u/(4*l) < 37/10000000-3/1000000) ∧
    (7/2-(3/2)*beta^2*(108/100) < (5/4 : Rat)) ∧
    (3*(96/100)/(4*l) > 6/5) := by decide +kernel

end TowerInterpolation
open TowerInterpolation
#print axioms residual
#print axioms concave_step
#print axioms iterate_bound
#print axioms eighths
#print axioms gains
