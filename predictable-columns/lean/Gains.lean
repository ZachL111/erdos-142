import Init

/-!
Collected low and high gains of Predictable columns and three-term
progressions. The inputs B, g, a and m are in units of
1/2,000,000. The conclusion 4,000,024 in these units is 2t + 0.00001.
The rational identities in Parameters.lean identify the coefficients.
-/

open Std Lean.Grind
namespace PredictableColumns

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The high estimate for the two possible outcomes. In the unflagged
    case the multiscale term m pays H₀. Otherwise the column estimate
    a pays at least H₀ + 1 in unscaled units. -/
theorem high_gain {a m : R}
    (h : (4000030 ≤ a ∧ 4000030 ≤ m) ∨ (6000030 ≤ a ∧ 0 ≤ m)) :
    (1000:R) * 4000024 < 674*a + 326*m := by grind

/-- Lower bound on the closed low wedge. The loss terms u and v
    are the positive parts of B minus the two pivots. For the
    coverage D only its two linear lower bounds are used. -/
theorem low_gain {B g D u v : R}
    (hg : 0 ≤ g)
    (cap : 1000000*(g-287153) ≤ 500001*(B-4851396))
    (hD : 0 ≤ D) (hD' : 10277100 + 3*g - 2*B ≤ D)
    (hu : u = 0 ∨ u = B-5138550)
    (hv : v = 0 ∨ v = B-5940000) :
    2284930776113360100000000000*4000024 <
      2298632940135307735200000000*B - 2326037268179203005600000000*1148660
      - 2106556186041935699170410000*g + 1149989929190823759006992963*D
      - 706893411433988959200000000*u - 263888928385545383366244800*v := by
  grind

#print axioms high_gain
#print axioms low_gain
end PredictableColumns
