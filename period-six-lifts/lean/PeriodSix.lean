import Init

namespace PeriodSix

/-- Four samples of a quadratic at offsets 0, 5, 18, 23.
    The identity is also the equality of the two secant slopes
    through pairs with the same midpoint. -/
theorem secants (a b c : Int) :
    13 * ((a + 23*b + 529*c) - a) =
    23 * ((a + 18*b + 324*c) - (a + 5*b + 25*c)) := by
  omega

theorem alternation (u v w x h : Int)
    (identity : 13 * (x-u) = 23 * (w-v))
    (cuts : (h ≤ u ∧ v < h ∧ h ≤ w ∧ x < h) ∨
            (u < h ∧ h ≤ v ∧ w < h ∧ h ≤ x)) : False := by
  omega

/-- Seven consecutive integer residues with vanishing third differences
    modulo 36. -/
theorem jump (a b c d e f g : Int)
    (d0 : (d-3*c+3*b-a)%36 = 0)
    (d1 : (e-3*d+3*c-b)%36 = 0)
    (d2 : (f-3*e+3*d-c)%36 = 0)
    (d3 : (g-3*f+3*e-d)%36 = 0)
    (sign : Int)
    (r0 : a%12=0) (r1 : (b-3*sign)%12=0) (r2 : (c-4*sign)%12=0) :
    (g-a+12*sign)%36=0 := by
  omega

theorem repeatCut (a b c d e f : Int) (s : Int)
    (sgn : s = 1 ∨ s = -1)
    (h0 : (b-a+s)%3=0) (h1 : (c-b+s)%3=0)
    (h2 : (d-c+s)%3=0) (h3 : (e-d+s)%3=0)
    (h4 : (f-e+s)%3=0) :
    (a%3=2 ∧ d%3=2) ∨ (b%3=2 ∧ e%3=2) ∨ (c%3=2 ∧ f%3=2) := by
  by_cases ha : a%3=2
  · exact Or.inl ⟨ha, by omega⟩
  by_cases hb : b%3=2
  · exact Or.inr (Or.inl ⟨hb, by omega⟩)
  exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Units of 1/156. Two intervals of length 96, one of length 86. -/
theorem width : (2*96 + (91-5))*234 = 139*(3*156) ∧
    139*11700 = 6949*234 + 234 := by decide

#print axioms secants
#print axioms alternation
#print axioms jump
#print axioms repeatCut
#print axioms width
end PeriodSix
