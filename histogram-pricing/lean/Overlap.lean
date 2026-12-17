import Init

/-!
The finite subset expansion used after averaging a likelihood over
independent Poisson counts. The probability calculation itself stays
in the paper. The input list in that application has distinct labels.
-/

open Std Lean.Grind
namespace HistogramPricing

variable {α R : Type} [CommRing R]

/-- Sum f over the subsequences of a list. Positions are distinguished. -/
def expand (w : List α) (f : List α → R) : R :=
  match w with
  | [] => f []
  | x :: xs => expand xs f + expand xs (fun I => f (x :: I))

/-- The multiplicative summand with arbitrary factors can be evaluated
    without generating all the subsets. -/
theorem product_expansion (w : List α) (u : α → R) (a : R) :
    expand w (fun I => a*(I.map u).prod) =
    a*(w.map (fun x => 1+u x)).prod := by
  induction w generalizing a with
  | nil => simp [expand]
  | cons x xs ih =>
    simp only [expand, List.map_cons, List.prod_cons]
    rw [ih]
    have tail : (fun I : List α => a*(u x*(I.map u).prod)) =
        (fun I : List α => (a*u x)*(I.map u).prod) := by
      funext I
      grind
    rw [tail, ih]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Only the values of f on subsequences of w need to be bounded. -/
theorem expand_le (w : List α) (f g : List α → R)
    (bound : ∀ I : List α, I.Sublist w → f I ≤ g I) :
    expand w f ≤ expand w g := by
  induction w generalizing f g with
  | nil =>
    simp only [expand]
    exact bound [] (by simp)
  | cons x xs ih =>
    have first := ih f g (by
      intro I h
      exact bound I (List.Sublist.cons x h))
    have second := ih (fun I => f (x::I)) (fun I => g (x::I)) (by
      intro I h
      exact bound (x::I) (List.Sublist.cons_cons x h))
    simp only [expand]
    grind

/-- After division by the individual noise means, the cap on each
    coefficient q(I) is a product. The empty coefficient may be below 1. -/
theorem overlap_bound (w : List α) (q : List α → R) (u : α → R)
    (cap : ∀ I : List α, I.Sublist w → q I ≤ (I.map u).prod) :
    expand w q ≤ (w.map (fun x => 1+u x)).prod := by
  have target : expand w (fun I => 1*(I.map u).prod) =
      (w.map (fun x => 1+u x)).prod := by
    rw [product_expansion]
    grind
  rw [← target]
  apply expand_le
  intro I h
  have := cap I h
  grind

#print axioms product_expansion
#print axioms expand_le
#print axioms overlap_bound
end HistogramPricing
