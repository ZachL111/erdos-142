import Init

/-!
Rectangle proof, algebra layer only.
All entropy inequalities depending on distributions occur as hypotheses.
The names x M A F p h c q r J B4 G are those of manuscript.md.
E is the cost log(1/eta). L is the natural log of the set size.
-/
open Std Lean.Grind
namespace WeightedRectangles
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Submodularity and diagonal inequalities imply (4.1) and (4.2). -/
theorem edges {x M A F p h c q r T f : R}
    (h₁ : h + 2*M - r + x ≤ 2*(M+p))
    (h₂ : A + q + (2*M-r+A) ≤ 2*(M+h))
    (hdiag : c+T ≤ 4*p) (hrow : F+2*x ≤ T)
    (hmore : f-M+x ≤ T)
    (hjoin : 2*M-r+2*x+F+A ≤ 2*f) :
    h ≤ 2*p-x+r ∧ q ≤ 2*(h-A)+r ∧ c ≤ 4*p-2*x-F ∧
    4*c ≤ 16*p-8*x-3*F-A+r := by
  grind

/-- Tests with signed noise and the fourfold test. -/
theorem difference {x A F p h c q r J B4 G u v d e L E : R}
    (hx : x=L-d) (hp : p=L+u-2*v)
    (hbox : 2*d+2*e+r ≤ 4*v+4*E)
    (hh : h ≤ 2*p-x+r) (hq : q ≤ 2*(h-A)+r)
    (hc : c ≤ 4*p-2*x-F)
    (hB : B4 ≤ 2*c-A+q)
    (hA : 2*x+G ≤ 2*A) (hF : 2*x+G ≤ 2*F)
    (hJ : x+G+F ≤ 2*J) (hG : x+G+J ≤ 2*B4) :
    9*G ≤ 32*u+64*E-8*r-32*e := by
  have bound₁ : 8*x+7*G ≤ 8*B4 := by grind
  have bound₂ : 19*G ≤ 64*(p-x)+8*q := by grind
  have bound₃ : 27*G ≤ 96*(p-x)+24*r := by grind
  grind

/-- The sum comparison. -/
theorem addition {x M A F p h c r J G u v d e L E : R}
    (hx : x=L-d) (hM : M=L-e) (hp : p=L+u-2*v)
    (hbox : 2*d+2*e+r ≤ 4*v+4*E)
    (hh : h ≤ 2*p-x+r) (hc : 4*c ≤ 16*p-8*x-3*F-A+r)
    (hJ : J ≤ c+h-A+M-x)
    (hG₁ : 2*x+G ≤ A+F) (hG₂ : x+G+F ≤ 2*J) :
    7*G ≤ 24*u+8*v+56*E-9*r-32*e := by
  have bound₁ : 3*x+2*G ≤ 2*J+A := by grind
  have bound₂ : 7*G ≤ 24*(p-x)+5*r+4*(M-x) := by grind
  grind

/-- Substitution at the two cutoffs. -/
theorem cutoffs {u v G E : R}
    (hv : 25*v ≤ 2*u) (hG : 7*G ≤ 24*u+8*v+56*E) :
    25*G ≤ 88*u+200*E := by
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem middle {t u : R} (h : 9*t=2*u) :
    9*(4*u-2*t)=32*u := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem reflection {t u : R} (h : 25*t=2*u) :
    25*(2*((u-2*t)+(u-t)))=88*u := by grind

#print axioms edges
#print axioms difference
#print axioms addition
#print axioms cutoffs
#print axioms middle
#print axioms reflection
end WeightedRectangles
