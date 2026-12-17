import Init

/-!
Collected low and high gains of Double compression and three-term
arithmetic progressions. The inputs B, g and d are in units of
1/2,000,000. The conclusion 4,000,044 in these units is 2t + 0.00002.
The rational identities in Parameters.lean identify the coefficients.
-/

open Std Lean.Grind
namespace DoubleCompression

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Lower bound for high labels. The positive part x is the excess
    of d over the sampling exponent. The variables u and v are the
    respective weighted insertion payments, already multiplied by
    the common denominator. Only lower bounds on them are needed. -/
theorem high_gain {d x u v : R} (hd : 0 ≤ d)
    (hx : x = 0 ∨ x = d - 4572520)
    (hu : 0 ≤ u)
    (hu' : 122635457725000 * 4000060 - 122522310905878*x ≤ u)
    (hv' : 17837884760000 * 4000060 - 12463423965416*x ≤ v) :
    222973559500000 * 4000044 <
      63224767173633*d + 82500217015000*4000060 + u + v := by
  grind

/-- Lower bound for low labels. The loss terms are the positive
    parts of B minus the two pivots. For the coverage D only its
    two linear lower bounds are used. This includes B arbitrarily
    far out on the unbounded interval. -/
theorem low_gain {B g D u v : R}
    (hg : 0 ≤ g)
    (cap : 1000000*(g-286203) ≤ 500001*(B-4855196))
    (hD : 0 ≤ D) (hD' : 10282800 + 3*g - 2*B ≤ D)
    (hu : u = 0 ∨ u = B-5141400)
    (hv : v = 0 ∨ v = B-7600000) :
    126902328590801530500000*4000044 <
      127170544695713074686250*B - 127706976905536163058750*1144920
      - 127706935329722741349975*g + 63625967802985732862598*D
      - 41755602010954477054710*u - 3058800295793273437896*v := by
  grind

#print axioms high_gain
#print axioms low_gain
end DoubleCompression
