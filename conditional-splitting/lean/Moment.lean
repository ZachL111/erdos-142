import Init

/-! Selected deductions for Conditional splitting and three-term progressions.
    The variables are real-valued quantities represented abstractly in an
    ordered commutative ring. No analytic estimate is axiomatized. -/

open Std Lean.Grind
namespace ConditionalSplitting

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- With a = √(1-δ), b = √δ and t the exponential penalty,
    the one-step conditional multiplier is at most one. -/
theorem binary {a b t : R} (hb : 0 ≤ b)
    (hp : a*a+b*b = 1) (ht : 2*t ≤ b) : a+b*t ≤ 1 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left ht hb
  have hs : 0 ≤ (1-a)*(1-a) := by
    by_cases h₁ : 0 ≤ 1-a
    · exact OrderedRing.mul_nonneg h₁ h₁
    · have h₂ : 0 ≤ a-1 := by grind
      have := OrderedRing.mul_nonneg h₂ h₂
      grind
  grind

/-- e = cE, l = total information, d = C' times the number of hits,
    x = kp and y = Ckp. -/
theorem energy {e l d x y : R}
    (h1 : 4*l ≤ e+16*x) (h2 : e-d-l ≤ y+2*x) (h3 : 4*d ≤ e) :
    e ≤ 2*y+12*x := by grind

/-- On the part where ξ f ≤ b use the interpolated kernel exponent.
    Here a = s f and z = ξ f, with three copies of the operator
    exponent and one of the Hilbert-Schmidt exponent, each doubled. -/
theorem kernel {a z b : R} (hz : z ≤ 4*a) :
    3*(-a)+(z-a-b) ≤ -b := by grind

/-- The complementary case uses the operator estimate alone. -/
theorem kernel_tail {a z b : R} (hz : z ≤ 4*a) (hb : b ≤ z) :
    4*(-a) ≤ -b := by grind

/-- Inverting T* on the band of squared scale H-v. The input
    k8 bounds the L² to L⁸ exponent for the kernel. -/
theorem inverse_band {H v b k8 : R} (h : 8*k8 ≤ 8*H-b) :
    4*(2*k8+v-H) ≤ 4*H+4*v-b := by grind

/-- Interpolate the two squared gains v and b/4-v with weights
    (4l-1)/3 and (4-4l)/3. Multiply by 15. -/
theorem band_gain {b l v : R} (hv : 5*v ≤ b) (hl : 8*l ≤ 5) :
    3*l*b ≤ 5*((4*l-1)*v+(1-l)*(b-4*v)) := by
  have hn : 0 ≤ 5-8*l := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hv hn
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Taking B = b/40 avoids division. The residual gains 8lB
    and the cross term gains l times the depth a minus 35B. -/
theorem balance {l B a : R} (hb : (35+8*l)*B = l*a) :
    8*l*B = l*a-35*B := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The interpolation formula at a nonnegative depth. -/
theorem blend {m p t g a l b : R}
    (hi : m+t*(2-l)*a = g) (hp : p-(2-l)*a = g)
    (hg : b = (1+t)*g) :
    b = m+t*p := by grind

#print axioms binary
#print axioms energy
#print axioms kernel
#print axioms kernel_tail
#print axioms inverse_band
#print axioms band_gain
#print axioms balance
#print axioms blend
end ConditionalSplitting
