import Init

/-! Selected exponent deductions for Predictable columns and three-term
    progressions. Ordered-ring statements use real-valued exponents
    abstractly. None of the probabilistic or analytic bounds is assumed
    without a theorem hypothesis. -/

open Std Lean.Grind
namespace PredictableColumns

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- At most f flagged positions can be lost to failures. Here
    x bounds the log count of sampled entries, n is log(NZ), and
    e is the per-slot perturbation. -/
theorem sampled {x n j f i e : R} (hi : i ≤ j) (hf : j-f ≤ i)
    (he : 0 ≤ e) (hx : x ≤ n-(2-e)*i) :
    x ≤ n-2*j+2*f+e*j := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hi he
  grind

/-- The diagonal after compression uses the square of the cutoff.
    Here t = T, r = T_R, v = T_J, and a = α. -/
theorem diagonal {x a j t r v d : R}
    (ht : t = r+v) (hd : t-x-2*a+d ≤ r-2*j) :
    d ≤ -v+x+2*a-2*j := by grind

/-- If the entry exponent is lowered by 2j, keeping the other
    factor unchanged gains at least 2(1-l)j. -/
theorem interpolate {l j a b x : R} (hl : l ≤ 1) (hx : x ≤ a-2*j) :
    (1-l)*x+l*b ≤ (1-l)*a+l*b-2*(1-l)*j := by
  have ht : 0 ≤ 1-l := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hx ht
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Take B = b/40. Balancing the first two terms of the split
    leaves their common improvement f intact. -/
theorem balance {l B a m f : R} (hb : (35+8*l)*B = l*a) :
    m+8*l*B+f = m+l*a-35*B+f := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Blend the two remaining bounds when the depth is nonnegative. -/
theorem blend {m p t g a l f : R}
    (hi : m+t*(2-l)*a+f = g) (hp : p-(2-l)*a+f = g) :
    (1+t)*g = m+t*p+(1+t)*f := by grind

/-- Keep one unit of gain for every flagged position. -/
theorem retain {l j t : R} (hj : 0 ≤ j) (hr : 1 ≤ 2*(1-l)*(1+t)) :
    j ≤ (1+t)*(2*(1-l)*j) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hr hj
  grind

#print axioms sampled
#print axioms diagonal
#print axioms interpolate
#print axioms balance
#print axioms blend
#print axioms retain
end PredictableColumns
