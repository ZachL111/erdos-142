import Init

/-!
Finite singular-value bounds used after restricting the rows.

Normalize each squared singular value by H, with r H⁸ equal to or
larger than the sixteenth-power budget. The list arguments below
give the sum bound r H for the retained part and the pointwise
bound H for the discarded part.
-/

open Std Lean.Grind
namespace DoubleCompression
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxHeartbeats 1000000

private theorem square_nn (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg hn hn
    grind

/-- Tangent inequality at one, obtained by three squares. -/
theorem eighth_power (x : R) : 8*x ≤ x^8+7 := by
  have := square_nn (x-1)
  have := square_nn (x^2-1)
  have := square_nn (x^4-1)
  grind

/-- Finite form, where the first list sum is its cardinality in R. -/
theorem sum_eighth (xs : List R) :
    8*xs.sum ≤ (xs.map fun x => x^8).sum
      + 7*(xs.map fun _ => (1:R)).sum := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := eighth_power x
    grind

/-- The retained normalized squared singular values sum to at most r. -/
theorem kept_sum {r : R} (xs : List R)
    (size : (xs.map fun _ => (1:R)).sum ≤ r)
    (budget : (xs.map fun x => x^8).sum ≤ r) :
    xs.sum ≤ r := by
  have := sum_eighth xs
  grind

private theorem lower_sum {x : R} (xs : List R) (lower : ∀ y ∈ xs, x ≤ y) :
    x*(xs.map fun _ => (1:R)).sum ≤ xs.sum := by
  induction xs with
  | nil => simp <;> grind
  | cons y ys ih =>
    have hy := lower y (by simp)
    have tail := ih (by intro z hz; exact lower z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Every discarded normalized squared singular value is at most
    one when it is bounded above by each of r retained entries. -/
theorem discarded_bound {r x : R} (xs : List R) (hr : 0 < r)
    (size : (xs.map fun _ => (1:R)).sum = r)
    (budget : (xs.map fun y => y^8).sum ≤ r)
    (lower : ∀ y ∈ xs, x ≤ y) :
    x ≤ 1 := by
  have h := lower_sum xs lower
  rw [size] at h
  have hs := kept_sum xs (show (xs.map fun _ => (1:R)).sum ≤ r by grind) budget
  by_cases hx : x ≤ 1
  · exact hx
  · have := OrderedRing.mul_lt_mul_of_pos_right (show 1 < x by grind) hr
    grind


/- In a list of occurrences each pair gives its weight and one real
   coordinate of the projected row. -/
def mass (xs : List (R × R)) : R := (xs.map fun a => a.1).sum
def first (xs : List (R × R)) : R := (xs.map fun a => a.1*a.2).sum
def second (xs : List (R × R)) : R := (xs.map fun a => a.1*(a.2*a.2)).sum

private theorem weighted_deviation (xs : List (R × R)) (x : R)
    (weights : ∀ a ∈ xs, 0 ≤ a.1) :
    0 ≤ second xs - 2*x*first xs + x*x*mass xs := by
  induction xs with
  | nil => simp [mass, first, second] <;> grind
  | cons a xs ih =>
    have tail := ih (by intro y hy; exact weights y (by simp [hy]))
    have head := OrderedRing.mul_nonneg (weights a (by simp)) (square_nn (a.2-x))
    simp only [mass, first, second, List.map_cons, List.sum_cons] at tail ⊢
    grind

/-- The weighted occurrence bound for each real coordinate. -/
theorem occurrence_square (xs : List (R × R))
    (weights : ∀ a ∈ xs, 0 ≤ a.1) :
    first xs * first xs ≤ mass xs * second xs := by
  induction xs with
  | nil => simp [mass, first, second] <;> grind
  | cons a xs ih =>
    have tail := ih (by intro y hy; exact weights y (by simp [hy]))
    have dev := weighted_deviation xs a.2
      (by intro y hy; exact weights y (by simp [hy]))
    have head := OrderedRing.mul_nonneg (weights a (by simp)) dev
    simp only [mass, first, second, List.map_cons, List.sum_cons] at tail head ⊢
    grind

#print axioms eighth_power
#print axioms sum_eighth
#print axioms kept_sum
#print axioms discarded_bound
#print axioms occurrence_square
end DoubleCompression
