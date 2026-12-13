import Init

/-!
Partial formal deductions for "A cubic bound in the Balog–Szemerédi–Gowers
theorem". Assume the Shannon inequalities on random variables and a conditional
independence identity. Prove the signed entropy inequalities by checking their
deterministic maps in an arbitrary additive group. The coupling construction
and the interpretation of entropy are external to this file.
-/
open Std Lean.Grind
namespace Cubic

variable {Ω R G A B C : Type}
def joint (a : Ω → A) (b : Ω → B) := fun i => (a i, b i)
infixr:65 " ⋈ " => joint
def Determines (a : Ω → A) (b : Ω → B) := ∀ i j, a i = a j → b i = b j
infix:50 " ⟹ " => Determines

/-- Entropy of observables with the three Shannon properties used here. -/
structure Shannon (Ω R : Type) [LE R] [Add R] where
  h : {A : Type} → (Ω → A) → R
  mono : ∀ {A B : Type} {a : Ω → A} {b : Ω → B}, a ⟹ b → h b ≤ h a
  sub : ∀ {A B : Type} (a : Ω → A) (b : Ω → B), h (a ⋈ b) ≤ h a + h b
  common : ∀ {A B C : Type} {a : Ω → A} {b : Ω → B} {c : Ω → C},
    a ⟹ c → b ⟹ c → h (a ⋈ b) + h c ≤ h a + h b

variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
    [OrderedRing R] (H : Shannon Ω R) [IntModule G] (s x y v : Ω → G)

def plus (a b : Ω → G) := fun i => a i + b i
def diff (a b : Ω → G) := fun i => a i - b i
def ci : Prop :=
  H.h (s ⋈ x ⋈ y ⋈ v) + H.h (s ⋈ x) = H.h (s ⋈ x ⋈ y) + H.h (s ⋈ x ⋈ v)

omit [IntModule G] in
/-- Conditional independence and equality of the SX, SY entropies suffice. -/
theorem replaceVertex (markov : ci H s x y v) (equal : H.h (s ⋈ x) = H.h (s ⋈ y)) :
    H.h (s ⋈ x ⋈ v) ≤ H.h (s ⋈ y ⋈ v) := by
  have a : (s ⋈ x ⋈ y) ⟹ (s ⋈ y) := by simp [Determines, joint]; grind
  have b : (s ⋈ y ⋈ v) ⟹ (s ⋈ y) := by simp [Determines, joint]; grind
  have c : ((s ⋈ x ⋈ y) ⋈ (s ⋈ y ⋈ v)) ⟹ (s ⋈ x ⋈ y ⋈ v) := by
    simp [Determines, joint]; grind
  have := H.common a b
  have hh := H.mono c
  unfold ci at markov
  grind

/-- First step of (10), uniform in either sign through the observable z. -/
theorem first (z : Ω → G) (markov : ci H s x y v)
    (hz : y ⟹ z) :
    H.h (s ⋈ plus x z) + H.h (s ⋈ x ⋈ v) - H.h (s ⋈ x)
      ≤ H.h (diff x v) + H.h (s ⋈ plus v z) := by
  have a : (diff x v ⋈ s ⋈ plus v z) ⟹ (s ⋈ plus x z) := by
    simp [Determines, joint, diff, plus]; grind
  have b : (s ⋈ x ⋈ y) ⟹ (s ⋈ plus x z) := by
    unfold Determines at hz
    simp [Determines, joint, plus]; grind
  have c : ((diff x v ⋈ s ⋈ plus v z) ⋈ (s ⋈ x ⋈ y)) ⟹ (s ⋈ x ⋈ y ⋈ v) := by
    simp [Determines, joint, diff]; grind
  have t := H.common a b
  have w := H.mono c
  have r := H.sub (diff x v) (s ⋈ plus v z)
  unfold ci at markov
  grind

/-- Second step (11) for sums. -/
theorem secondSum :
    H.h (s ⋈ plus v y) + H.h (s ⋈ y ⋈ v)
    ≤ H.h s + H.h y + H.h (diff v s) + H.h v + H.h (diff y s) := by
  have a : (y ⋈ diff v s) ⟹ diff (plus v y) s := by
    simp [Determines, joint, diff, plus]; grind
  have b : (v ⋈ diff y s) ⟹ diff (plus v y) s := by
    simp [Determines, joint, diff, plus]; grind
  have c : ((y ⋈ diff v s) ⋈ (v ⋈ diff y s)) ⟹ (s ⋈ y ⋈ v) := by
    simp [Determines, joint, diff]; grind
  have d : (s ⋈ diff (plus v y) s) ⟹ (s ⋈ plus v y) := by
    simp [Determines, joint, diff, plus]; grind
  have e := H.mono d
  have f := H.sub s (diff (plus v y) s)
  have t := H.common a b
  have w := H.mono c
  have u := H.sub y (diff v s)
  have r := H.sub v (diff y s)
  grind

/-- Second step (11) for differences. -/
theorem secondDifference :
    H.h (s ⋈ diff v y) + H.h (s ⋈ y ⋈ v)
    ≤ H.h s + H.h y + H.h (diff v s) + H.h v + H.h (diff y s) := by
  have a : (diff v s ⋈ diff y s) ⟹ diff v y := by
    simp [Determines, joint, diff]; grind
  have b : (v ⋈ y) ⟹ diff v y := by
    simp [Determines, joint, diff]; grind
  have c : ((diff v s ⋈ diff y s) ⋈ (v ⋈ y)) ⟹ (s ⋈ y ⋈ v) := by
    simp [Determines, joint, diff]; grind
  have t := H.common a b
  have w := H.mono c
  have u := H.sub (diff v s) (diff y s)
  have r := H.sub v y
  have f := H.sub s (diff v y)
  grind

/-- Equation (12) before inserting the lower bound (5), simultaneously
for both signs. Written as a difference of joint entropies. -/
theorem signedPath (markov : ci H s x y v)
    (equal : H.h (s ⋈ x) = H.h (s ⋈ y))
    (hy : H.h y = H.h x) (hv : H.h v = H.h x)
    (hys : H.h (diff y s) = H.h (diff x s))
    (hvs : H.h (diff v s) = H.h (diff x s)) :
    let bound := H.h (diff x v) + 2*H.h (diff x s)
                  - 2*H.h (s ⋈ x ⋈ v) + 2*H.h x + H.h s
    H.h (s ⋈ plus x y) - H.h (s ⋈ x) ≤ bound ∧
    H.h (s ⋈ diff x y) - H.h (s ⋈ x) ≤ bound := by
  have a := replaceVertex H s x y v markov equal
  have b := first H s x y v y markov (by intro i j e; exact e)
  have c := first H s x y v (fun i => -y i) markov
    (by intro i j e; exact congrArg Neg.neg e)
  have minus (w : Ω → G) : plus w (fun i => -y i) = diff w y := by
    funext i
    simp [plus, diff, AddCommGroup.sub_eq_add_neg]
  rw [minus x, minus v] at c
  have hp := secondSum H s y v
  have hm := secondDifference H s y v
  dsimp only
  grind

/-- Scalar form of the final step. The input bounds use the reference
laws on (S,X), on X, and on the two differences. The scaling hypothesis
is the averaged conclusion of Lemma 4. -/
theorem cubic {g d ρ ℓ u v₁ v₂ L LS SX O J I w p b : R}
    (hρ : ρ ≤ d)
    (hL : L ≤ ℓ) (hS : LS ≤ ℓ)
    (hSX : SX = 2*ℓ - v₂ - ρ)
    (hO : 2*ℓ + g - v₂ - 2*d - 4 ≤ O)
    (hprojection : ℓ - L - w ≤ ρ)
    (hscale : 2*w ≤ v₁ - I)
    (hchain : J = 2*SX - LS - I)
    (hpath : O - SX ≤ p + 2*b - 2*J + 2*L + LS)
    (hp : p ≤ ℓ + u - 2*v₁)
    (hb : b ≤ ℓ + u - 2*v₂) :
    g ≤ 3*u + 9*d + 4 := by
  have hj : 3*ℓ - v₁ - 2*v₂ - 4*ρ ≤ J := by grind
  have hg : g ≤ 3*u + 7*ρ + 2*d + 4 := by grind
  grind

#print axioms replaceVertex
#print axioms first
#print axioms secondSum
#print axioms secondDifference
#print axioms signedPath
#print axioms cubic

end Cubic
