import Init
open Std Lean.Grind

namespace ContactAssembly

/-- Abstract contact-vs-physical contradiction in the growing-multiplicity regime
    (Section 7). With count-group interpolation weight `mu = 1 - 1/v` (cleared by
    multiplying by `v > 0`), the upper bound `3 * (v - 1) * z + P <= v * c0` and
    the physical lower bound `c * z <= P` imply `(3 * v - (3 - c)) * z <= v * c0`. -/
theorem growing_kappa_assembly
    {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
    {v c c0 z P : R}
    (hUpper : 3 * (v - 1) * z + P ≤ v * c0)
    (hPhys : c * z ≤ P) :
    (3 * v - (3 - c)) * z ≤ v * c0 := by
  grind

/-- Abstract contact-vs-physical contradiction in the bounded-multiplicity regime
    (Section 7). From the interpolated physical lower bound
    `(3 * v - (3 - c) * u) * z <= v * P` and the bounded-multiplicity cover upper
    bound `P <= c0` (with `v >= 0`), we obtain `(3 * v - (3 - c) * u) * z <= v * c0`. -/
theorem bounded_kappa_assembly
    {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]
    {v u c c0 z P : R}
    (hv : 0 ≤ v)
    (hPhys : (3 * v - (3 - c) * u) * z ≤ v * P)
    (hUpper : P ≤ c0) :
    (3 * v - (3 - c) * u) * z ≤ v * c0 := by
  have h1 : v * P ≤ v * c0 := OrderedRing.mul_le_mul_of_nonneg_left hUpper hv
  grind

/-- Exact integer arithmetic verification of ALL contact parameter margins and
    both contradictions (growing-multiplicity and bounded-multiplicity) at the
    main exponent `A0 = 1.7351` (`< 1/3.7351`).
    Scaled by `10^6`:
      A0    = 1735100, nu0   = 132452, t  = 1132455, c  = 1867548,
      R     = 1730000, delta = 132500, d0 = 1320000, tc = 1545000,
      tbdd  = 1000001.
    And `c0 = 20000005 / 10^7`, `c1 = 10^8`, so `zMin = (c1 - c0) / c1 = (10^15 - 20000005) / 10^15`. -/
theorem exact_contact_A17351 :
    let S : Int := 1000000
    let A0 : Int := 1735100
    let nu0 : Int := 132452
    let t : Int := 1132455
    let c : Int := 1867548
    let R : Int := 1730000
    let delta : Int := 132500
    let d0 : Int := 1320000
    let tc : Int := 1545000
    let tbdd : Int := 1000001
    let c0Num : Int := 20000005
    let c0Den : Int := 10000000
    let c1 : Int := 100000000
    -- Parameter inequalities (all strict)
    2 * nu0 > 2 * S - A0 ∧
    R < A0 ∧
    R + nu0 < 2 * S ∧
    S + nu0 < t ∧
    nu0 < delta ∧
    t + delta < tc - 2 * nu0 ∧
    t + delta < d0 ∧
    d0 < tc - nu0 ∧
    t + 4 * delta < R ∧
    tc > S + 2 * nu0 ∧
    -- Growing-kappa contradiction: (3*t - (3*S - c)) * (c1*c0Den - c0Num) > t * c0Num * c1
    (3 * t - (3 * S - c)) * (c1 * c0Den - c0Num) > t * c0Num * c1 ∧
    -- Bounded-kappa contradiction: (3*t*S - (3*S - c)*tbdd) * (c1*c0Den - c0Num) > t * S * c0Num * c1
    (3 * t * S - (3 * S - c) * tbdd) * (c1 * c0Den - c0Num) > t * S * c0Num * c1 := by
  decide

/-- Exact integer arithmetic verification of the companion high-margin showcase
    at `A0 = 1.7352` (`< 1/3.7352`) with `c0 = 2.000001`, `c1 = 10^7`, `tbdd = 1.00001`. -/
theorem exact_contact_A17352 :
    let S : Int := 1000000
    let A0 : Int := 1735200
    let nu0 : Int := 132410
    let t : Int := 1132430
    let c : Int := 1867600
    let R : Int := 1730000
    let delta : Int := 132500
    let d0 : Int := 1320000
    let tc : Int := 1545000
    let tbdd : Int := 1000010
    let c0Num : Int := 2000001
    let c0Den : Int := 1000000
    let c1 : Int := 10000000
    2 * nu0 > 2 * S - A0 ∧
    R < A0 ∧
    R + nu0 < 2 * S ∧
    S + nu0 < t ∧
    nu0 < delta ∧
    t + delta < tc - 2 * nu0 ∧
    t + delta < d0 ∧
    d0 < tc - nu0 ∧
    t + 4 * delta < R ∧
    tc > S + 2 * nu0 ∧
    (3 * t - (3 * S - c)) * (c1 * c0Den - c0Num) > t * c0Num * c1 ∧
    (3 * t * S - (3 * S - c) * tbdd) * (c1 * c0Den - c0Num) > t * S * c0Num * c1 := by
  decide

end ContactAssembly

#print axioms ContactAssembly.growing_kappa_assembly
#print axioms ContactAssembly.bounded_kappa_assembly
#print axioms ContactAssembly.exact_contact_A17351
#print axioms ContactAssembly.exact_contact_A17352
