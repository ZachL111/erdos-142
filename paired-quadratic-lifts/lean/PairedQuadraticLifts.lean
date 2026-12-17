import Init

namespace PairedQuadraticLifts

/-!
Finite arithmetic for paired quadratic lifts. The positional identities use
integers in an arbitrary common unit. The paper treats real intervals,
circle lifts, binning, counting and the analytic logarithm bounds.
-/

theorem five_interpolation (a b c d e : Int)
    (h : a + 3*c = 3*b + d) (k : e + 3*c = b + 3*d) :
    8*b = 3*a - e + 6*c ∧ 8*d = 3*e - a + 6*c := by constructor <;> omega

theorem seven_interpolation (b c d e f g : Int)
    (i : e + 3*c = b + 3*d)
    (j : c + 3*e = 3*d + f) (k : g + 3*e = d + 3*f) :
    8*g = 3*b - 10*d + 15*f ∧ 4*(c+e) = b + f + 6*d := by constructor <;> omega

theorem seven_end_negative (m p₁ p₂ p₃ p₄ p₅ p₆ : Int)
    (h₁ : p₁ < m) (h₅ : p₅ < 0) (h₆ : 0 ≤ p₆) (h₂ : 0 ≤ p₂) (h₄ : 0 ≤ p₄)
    (h : 8*p₆ = 3*p₁ - 10*p₃ + 15*p₅) (k : p₂ + 3*p₄ = 3*p₃ + p₅) :
    10*p₃ < 3*m ∧ 10*(p₂ + 3*p₄) < 9*m ∧ p₂ < m ∧ p₄ < m := by repeat first | constructor | omega

theorem seven_all_high (m p₀ p₁ p₂ p₃ p₄ p₅ : Int)
    (h₁ : p₁ < m) (h₃ : p₃ < m) (h₅ : p₅ < m) (h₂₄ : p₂ ≤ p₄)
    (h : 4*(p₂+p₄) = p₁+p₅+6*p₃)
    (k : p₀+3*p₂ = 3*p₁+p₃) (l : p₂ + 3*p₄ = 3*p₃+p₅) :
    p₂ < m ∧ (p₀ < m ∨ p₄ < m) := by
  constructor
  · omega
  · by_cases H : p₀ < m
    · exact Or.inl H
    · exact Or.inr (by omega)

theorem small_multiple (m t : Int) (h₀ : 0 < m) (h₁ : -m < t) (h₂ : t < m)
    (h : m ∣ t) : t = 0 := by
  obtain ⟨z,hz⟩ := h
  by_cases H : z = 0
  · rw [hz, H, Int.mul_zero]
  by_cases P : z < 0
  · have h' : m*z ≤ m*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · have h' : m*1 ≤ m*z := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem opposite_arcs (d a b c e : Int)
    (hd : 0 < d) (ha : -d ≤ a ∧ a < 4*d) (he : -d ≤ e ∧ e < 4*d)
    (hb : 3*d ≤ b ∧ b < 4*d) (hc : -d ≤ c ∧ c < 0)
    (h : 16*d ∣ 2*(b-c) - (a-e)) : False := by
  have hz := small_multiple _ _ (by omega) (by omega) (by omega) h
  omega

theorem matching_arcs (d b c u : Int)
    (hd : 0 < d) (hu : 0 ≤ u ∧ u < 12*d)
    (hbc : (-d ≤ b ∧ b < 0 ∧ -d ≤ c ∧ c < 0) ∨
      (3*d ≤ b ∧ b < 4*d ∧ 3*d ≤ c ∧ c < 4*d))
    (h : 16*d ∣ u - (3*b+c)) : False := by
  have hz := small_multiple _ _ (by omega) (by omega) (by omega) h
  omega

theorem single_high (m a b v w e x y : Int)
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v)
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m)
    (hw : w = a + 3*b + 3*v) (he : e = 3*a + 6*b + 8*v)
    (h₁ : 0 < w ∧ w < 4*m) (h₂ : y < e ∧ e < 8*m+y)
    (h₃ : (4*m ∣ w-x) ∨ (4*m ∣ w-3*m-x)) (h₄ : 4*m ∣ e-y) : False := by
  have hd : 4*m ∣ (e-y) - 4*m := Int.dvd_sub h₄ (Int.dvd_refl _)
  have hz := small_multiple _ _ (by omega) (by omega) (by omega) hd
  cases h₃ with
  | inl h =>
      have hW := small_multiple _ _ (by omega) (by omega) (by omega) h
      omega
  | inr h =>
      have hW := small_multiple _ _ (by omega) (by omega) (by omega) h
      omega

/-! A row gives the endpoints of a strip in units of 1/324 and the
    endpoints of its U interval in units of 1/2592. The stored left
    endpoint has an extra 162 so the negative arc uses only naturals. -/
structure Row where
  x : Nat
  y : Nat
  l : Nat
  r : Nat

def ordinary : List Row :=
  [⟨0,1,242,324⟩, ⟨1,6,234,324⟩, ⟨6,7,218,333⟩, ⟨7,9,216,336⟩,
   ⟨9,24,162,432⟩, ⟨24,25,162,468⟩, ⟨25,27,162,480⟩, ⟨27,28,162,488⟩,
   ⟨28,33,162,504⟩, ⟨33,34,162,536⟩, ⟨34,36,162,540⟩, ⟨36,81,162,648⟩]

def hulls : List Row := ⟨81,108,0,648⟩ :: ordinary

def strips : Nat → List Row → Bool
  | x, [] => x == 81
  | x, a::as => x == a.x && decide (a.x < a.y ∧ 162 ≤ a.l ∧ a.l < a.r+162 ∧ a.r ≤ 648)
              && strips a.y as

def areaUnits : List Row → Nat
  | [] => 27 * (2*162)
  | a::as => (a.y-a.x)*(a.r+162-a.l) + areaUnits as

theorem five_area :
    strips 0 ordinary = true ∧
    31104 * areaUnits ordinary = 1955 * 324 * 2592 ∧
    16 * (1955 : Int) > 31104 := by decide +kernel

def pairActive (a b : Row) : Bool := Nat.blt (a.x + 3*b.x) 108
def pairBound (a b : Row) : Bool :=
  Nat.ble 648 (a.l + 3*b.l) && Nat.ble (a.r + 3*b.r) 1944

def tripleActive (a b c : Row) : Bool :=
  Nat.blt (c.x + 3*b.x) 27 && Nat.blt (3*c.x + 6*b.x) a.y &&
  Nat.blt (3*a.x + 6*b.x) (216 + c.y)
def tripleBound (a b c : Row) : Bool :=
  Nat.blt (a.r + 3*b.r + 486) 2592 && Nat.ble (c.r + 1458) (3*a.l + 6*b.l) &&
  Nat.ble (3*a.r + 6*b.r + 1458) (5184 + c.l)

def total (f : Row → Nat) : List Row → Nat
  | [] => 0
  | a::as => f a + total f as

def pairs (f : Row → Row → Bool) : Nat :=
  total (fun a => total (fun b => if f a b then 1 else 0) hulls) hulls

def screenedTriples (f : Row → Row → Row → Bool) : Nat :=
  total (fun b => total (fun c => if c.x + 3*b.x < 27 then
    total (fun a => if f a b c then 1 else 0) ordinary else 0) ordinary) ordinary

set_option maxHeartbeats 1600000 in
theorem five_two_high :
    pairs pairActive = 102 ∧
    pairs (fun a b => pairActive a b && !(pairBound a b)) = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem five_one_high :
    screenedTriples tripleActive = 85 ∧
    screenedTriples (fun a b c => tripleActive a b c && !(tripleBound a b c)) = 0 := by
  decide +kernel

/-- Seven terms in units of 1/36 for the first coordinate and 1/560 for U.
The two disjoint high arcs contribute 70 units of width. -/
theorem seven_area_and_bounds :
    let a := 12
    let b := 72
    0 < a ∧ a < b ∧ b ≤ 105 ∧
    140 + 3*b + 105 < 560 ∧
    6*a ≥ b ∧ 420 + 6*b + 280 ≤ 1120 + a ∧
    168 * ((b-a) + 2*105 + 6*140 + 3*70) = 11 * 36 * 560 ∧
    11 * 90^2 > 168 * 23^2 := by decide +kernel

/-!
The logarithm calculations are separate rational certificates. For 1 ≤ a/b ≤ 2,
floor each of the 24 positive-series terms in units 10^(-24). The floor loss
is less than 24 units. The paper proves that the series tail costs less than
one unit, using the numerical inequality below. Cubing each decimal endpoint
and cross-multiplying then suffices.
-/

def scale : Nat := 10^24

def partialSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let i := 2*k+1
    partialSum a b k + (2*scale*(a-b)^i) / (i*(a+b)^i)

def lnLower (a b : Nat) := partialSum a b 24
def lnUpper (a b : Nat) := lnLower a b + 25

def unit (a b : Nat) := Nat.blt 0 b && Nat.ble b a && Nat.ble a (2*b)

/-- Bounds for 54*(u/v)*log₂(a/b)*log₂(8c/d) between the cubes of
    z*10^(-12) and (z+1)*10^(-12). -/
def enclosure (a b c d u v z : Nat) : Bool :=
  unit a b && unit c d && Nat.blt 0 u && Nat.blt 0 v &&
  Nat.blt (z^3 * v * (lnUpper 2 1)^2)
    (10^36 * 54*u * lnLower a b * (3 * lnLower 2 1 + lnLower c d)) &&
  Nat.blt (10^36 * 54*u * lnUpper a b * (3 * lnUpper 2 1 + lnUpper c d))
    ((z+1)^3 * v * (lnLower 2 1)^2)

theorem series_parameters :
    9 * scale < 196 * 3^49 ∧ 0 < lnLower 2 1 ∧
    8*3888 = 31104 ∧ 8*21 = 168 ∧ 8*2025*529 = 8100*1058 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem five_coefficient :
    enclosure 3 2 3888 1955 1 1 5014554416208 = true ∧
    enclosure 3 2 2 1 1 1 5017960740517 = true ∧
    5014554416209 < 5017960740517 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem seven_coefficient :
    enclosure 4 3 21 11 2 3 3887768454797 = true ∧
    enclosure 4 3 2025 1058 2 3 3888986097094 = true ∧
    3887768454798 < 3888986097094 := by decide +kernel

#print axioms five_interpolation
#print axioms seven_interpolation
#print axioms seven_end_negative
#print axioms seven_all_high
#print axioms small_multiple
#print axioms opposite_arcs
#print axioms matching_arcs
#print axioms single_high
#print axioms five_area
#print axioms five_two_high
#print axioms five_one_high
#print axioms seven_area_and_bounds
#print axioms series_parameters
#print axioms five_coefficient
#print axioms seven_coefficient

end PairedQuadraticLifts
