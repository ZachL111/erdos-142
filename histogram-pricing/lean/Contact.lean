import Init

/-!
Rational endpoint checks and the two contact comparisons with symbolic
physical exponent t. All symbolic inequalities have denominators cleared.
-/

open Std Lean.Grind
namespace HistogramPricing

def barNu : Rat := 1/7
def start : Rat := 6/5
def finishRank : Rat := 17/10
def v : Rat := 1
def tcMin : Rat := 8/5
def tcMax : Rat := 161/100
def rowExponent : Rat := 3/20
def rarity : Rat := 13/10
def ε₀ : Rat := 1/100
def ε₁ : Rat := 1/100

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem endpoints :
    1 - (12/7 : Rat)/2 = barNu ∧
    (1 : Rat)/(2+12/7) = 7/26 ∧
    1 < start ∧ start < finishRank ∧ finishRank < 12/7 ∧
    finishRank+barNu < 2 ∧
    1 < tcMin ∧ tcMin < tcMax ∧ tcMax < finishRank ∧
    1+2*barNu < tcMin := by decide +kernel

theorem row_checks :
    0 < v ∧ barNu < rowExponent ∧
    v+rowExponent < tcMin-2*barNu ∧
    v+rowExponent < rarity ∧ rarity < tcMin-barNu ∧
    v+4*rowExponent < finishRank ∧
    0 < ε₀ ∧ 0 < ε₁ ∧ ε₁ < rowExponent ∧
    v+2*rowExponent+2*ε₀ < finishRank ∧
    v+3*rowExponent+ε₁+2*ε₀ < finishRank := by decide +kernel

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The strict rank and multiplicity inequalities for every A above
    the open threshold and every nu in its allowed range. -/
theorem above_threshold {A nu : R}
    (hA : 12 < 7*A) (hnu : 7*nu ≤ 1) :
    14-7*A < 2 ∧ 17 < 10*A ∧ 70*nu+119 < 140 := by
  grind

/-- The relation with the physical exponent determines a positive
    slack g smaller than one. -/
theorem slack {t g : R}
    (ht : 36 < 35*t) (defn : 35*t*(1-g) = 36) :
    0 < g ∧ g < 1 := by
  have hpos : 0 < 35*t := by grind
  constructor
  · by_cases h : 0 < g
    · exact h
    · have := OrderedRing.mul_le_mul_of_nonneg_left
        (show g ≤ 0 by grind) (show 0 ≤ 35*t by grind)
      grind
  · by_cases h : g < 1
    · exact h
    · have := OrderedRing.mul_le_mul_of_nonneg_left
        (show 1-g ≤ 0 by grind) (show 0 ≤ 35*t by grind)
      grind

/-- This includes the growing case u=1 and all u in the bounded
    contact interval. -/
theorem in_range {t g u : R}
    (ht : 36 < 35*t) (defn : 35*t*(1-g) = 36)
    (lo : 1 ≤ u) (hi : 4*u ≤ 4+g) :
    u < t ∧ 8+3*g ≤ 4*(3-(1-g)*u) := by
  obtain ⟨hg,hg'⟩ := slack ht defn
  have gu := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ g by grind)
  have coef : 4*((1-g)*u) ≤ 4-3*g := by grind
  have cmp : 35*u*(1-g) < 35*t*(1-g) := by grind
  by_cases h : u < t
  · exact ⟨h, by grind⟩
  · have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 35*t ≤ 35*u by grind) (show 0 ≤ 1-g by grind)
    grind

/-- From c₀=2+g/8, c₁=64/g and c₁(1-z) ≤ c₀. -/
theorem weight_margin {g c₀ c₁ z : R}
    (hg : 0 < g) (hg' : g < 1)
    (cdef : 8*c₀ = 16+g) (large : g*c₁ = 64)
    (weight : c₁*(1-z) ≤ c₀) :
    64-3*g ≤ 64*z ∧ c₀ < 3*z := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left weight (show 0 ≤ g by grind)
  have small : c₀ < 3 := by grind
  have := OrderedRing.mul_lt_mul_of_pos_left small hg
  have rew : g*(c₁*(1-z)) = 64*(1-z) := by
    rw [← large]
    grind
  grind

/-- Strict surplus after multiplying by 256. -/
theorem positive_gap {g c₀ : R}
    (hg : 0 < g) (hg' : g < 1) (cdef : 8*c₀ = 16+g) :
    256*c₀ < (8+3*g)*(64-3*g) := by
  have h := OrderedRing.mul_pos hg (show 0 < 136-9*g by grind)
  grind

/-- The normalized physical lower bound strictly exceeds the upper
    allowance. In particular an upper bound of c₀ is inconsistent. -/
theorem contact_comparison {t g u c₀ c₁ z : R}
    (ht : 36 < 35*t) (defn : 35*t*(1-g) = 36)
    (lo : 1 ≤ u) (hi : 4*u ≤ 4+g)
    (cdef : 8*c₀ = 16+g) (large : g*c₁ = 64)
    (weight : c₁*(1-z) ≤ c₀) :
    u < t ∧ c₀ < (3-(1-g)*u)*z := by
  obtain ⟨hg,hg'⟩ := slack ht defn
  obtain ⟨ut,c⟩ := in_range ht defn lo hi
  have zmin := (weight_margin hg hg' cdef large weight).1
  have gap := positive_gap hg hg' cdef
  have left := OrderedRing.mul_le_mul_of_nonneg_right c
    (show 0 ≤ 64-3*g by grind)
  have right := OrderedRing.mul_le_mul_of_nonneg_left zmin
    (show 0 ≤ 4*(3-(1-g)*u) by grind)
  exact ⟨ut, by grind⟩

#print axioms endpoints
#print axioms row_checks
#print axioms above_threshold
#print axioms slack
#print axioms in_range
#print axioms weight_margin
#print axioms positive_gap
#print axioms contact_comparison
end HistogramPricing
