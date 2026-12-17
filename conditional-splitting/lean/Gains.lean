import Init

/-!
Collected low and high gains of Conditional splitting and three-term
progressions. The inputs B, g and d are in units of
1/2,000,000. The conclusion 4,000,024 in these units is 2t + 0.00001.
The rational identities in Parameters.lean identify the coefficients.
-/

open Std Lean.Grind
namespace ConditionalSplitting

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Lower bound for high labels. The positive part x is the excess
    of d over the sampling exponent. The variables u and v are the
    respective weighted insertion payments, already multiplied by
    the common denominator. Only lower bounds on them are needed. -/
theorem high_gain {d x u v : R} (hd : 0 ≤ d)
    (hx : x = 0 ∨ x = d - 4572880)
    (hu : 0 ≤ u)
    (hu' : 114041787763050000 * 4000040 - 113949330386570393*x ≤ u)
    (hv' : 16513717137750000 * 4000040 - 11534918335019100*x ≤ v) :
    194279025150000000 * 4000024 <
      58674148831389827*d + 63723520249200000*4000040 + u + v := by
  grind

/-- Lower bound for low labels. The loss terms are the positive
    parts of B minus the two pivots. For the coverage D only its
    two linear lower bounds are used. This includes B arbitrarily
    far out on the unbounded interval. -/
theorem low_gain {B g D u v : R}
    (hg : 0 ≤ g)
    (cap : 1000000*(g-286403) ≤ 500001*(B-4854396))
    (hD : 0 ≤ D) (hD' : 10281600 + 3*g - 2*B ≤ D)
    (hu : u = 0 ∨ u = B-5140800)
    (hv : v = 0 ∨ v = B-7600000) :
    6011023520714325060150000000*4000024 <
      6028449018186449070039600000*B - 6063300013130697089818800000*1145680
      - 6063297912707464341422116950*g + 3021555617434161414007870823*D
      - 1938507349756386585133973915*u - 154044816135004993280940900*v := by
  grind

#print axioms high_gain
#print axioms low_gain
end ConditionalSplitting
