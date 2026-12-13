import Init
set_option Elab.async false


/-! A circle lemma for five terms after choosing representatives.
    Clear all denominators by the common factor Q and reverse if needed
    so that the scaled step t is in [0,Q/2]. -/
namespace FiveTerms
variable {Q : Int}

/-- Signed representative x, residue y of 2x mod Q, weight w equal to |x|. -/
def Point (Q η x y w : Int) : Prop :=
  -Q ≤ 3*x ∧ 3*x < Q ∧
  ((x ≤ -η ∧ y = 2*x+Q ∧ w = -x) ∨ (η ≤ x ∧ y = 2*x ∧ w = x))

def Step (Q t a b : Int) : Prop := b-a = t ∨ b-a = t-Q

def Linear (a b c d e : Int) : Prop :=
  b-a = c-b ∧ c-b = d-c ∧ d-c = e-d

theorem shortStep {η t a b u v r s : Int}
    (ha : Point Q η a u r) (hb : Point Q η b v s)
    (hs : Step Q t a b) (ht : 3*t ≤ Q) : b-a = t := by
  have aa := ha.2.1
  have bb := hb.1
  clear ha hb
  unfold Step at hs
  omega

theorem longStep {η t a b u v r s : Int}
    (hp : 0 < η) (ha : Point Q η a u r) (hb : Point Q η b v s)
    (hs : Step Q t a b) (ht : Q < 3*t) (hu : 2*t ≤ Q) :
    v-u = 2*t-Q ∧ ((a ≤ -η ∧ η ≤ b ∧ b-a = t) ∨
      (η ≤ a ∧ b ≤ -η ∧ b-a = t-Q)) := by
  rcases ha with ⟨a₁, a₂, a₃⟩
  rcases hb with ⟨b₁, b₂, b₃⟩
  rcases hs with h | h
  · have a₀ : a < 0 := by clear a₃ b₃; omega
    have b₀ : 0 < b := by clear a₃ b₃; omega
    clear a₁ a₂ b₁ b₂
    exact ⟨by omega, Or.inl (by omega)⟩
  · have a₀ : 0 < a := by clear a₃ b₃; omega
    have b₀ : b < 0 := by clear a₃ b₃; omega
    clear a₁ a₂ b₁ b₂
    exact ⟨by omega, Or.inr (by omega)⟩

theorem midpoint {η a c e u w z A C E : Int}
    (hp : 0 < η)
    (ha : Point Q η a u A) (hc : Point Q η c w C) (he : Point Q η e z E)
    (hm : a+e = 2*c) :
    0 ≤ A+E-2*C ∧ (2*η ≤ A+E-2*C ∨ (a ≤ -η ∧ e ≤ -η) ∨ (η ≤ a ∧ η ≤ e)) := by
  have aa : (a ≤ -η ∧ A = -a) ∨ (η ≤ a ∧ A = a) := by
    rcases ha.2.2 with h | h
    · exact Or.inl ⟨h.1,h.2.2⟩
    · exact Or.inr ⟨h.1,h.2.2⟩
  have cc : C = -c ∧ c ≤ -η ∨ C = c ∧ η ≤ c := by
    rcases hc.2.2 with h | h
    · exact Or.inl ⟨h.2.2,h.1⟩
    · exact Or.inr ⟨h.2.2,h.1⟩
  have ee : (e ≤ -η ∧ E = -e) ∨ (η ≤ e ∧ E = e) := by
    rcases he.2.2 with h | h
    · exact Or.inl ⟨h.1,h.2.2⟩
    · exact Or.inr ⟨h.1,h.2.2⟩
  clear ha hc he
  omega

theorem negLift {η a u A : Int} (hp : 0 < η) (ha : Point Q η a u A)
    (h : a ≤ -η) : u = 2*a+Q := by
  have r := ha.2.2
  omega

theorem posLift {η a u A : Int} (hp : 0 < η) (ha : Point Q η a u A)
    (h : η ≤ a) : u = 2*a := by
  have r := ha.2.2
  omega

/-- Every row has nonnegative excess. Any row of excess less than 2η lifts. -/
theorem circle {η t a b c d e u v w y z A B C D E : Int}
    (hp : 0 < η) (ht : 0 ≤ t) (hu : 2*t ≤ Q)
    (ha : Point Q η a u A) (hb : Point Q η b v B) (hc : Point Q η c w C)
    (hd : Point Q η d y D) (he : Point Q η e z E)
    (h₀ : Step Q t a b) (h₁ : Step Q t b c) (h₂ : Step Q t c d) (h₃ : Step Q t d e) :
    0 ≤ A+E-2*C ∧ (2*η ≤ A+E-2*C ∨ Linear u v w y z) := by
  by_cases h : 3*t ≤ Q
  · have q₀ := shortStep ha hb h₀ h
    have q₁ := shortStep hb hc h₁ h
    have q₂ := shortStep hc hd h₂ h
    have q₃ := shortStep hd he h₃ h
    have hm : a+e = 2*c := by omega
    have hh := midpoint hp ha hc he hm
    refine ⟨hh.1, ?_⟩
    rcases hh.2 with hbig | hm | hm
    · exact Or.inl hbig
    · have u₀ := negLift hp ha hm.1
      have u₁ := negLift hp hb (by omega)
      have u₂ := negLift hp hc (by omega)
      have u₃ := negLift hp hd (by omega)
      have u₄ := negLift hp he hm.2
      exact Or.inr (by unfold Linear; omega)
    · have u₀ := posLift hp ha hm.1
      have u₁ := posLift hp hb (by omega)
      have u₂ := posLift hp hc (by omega)
      have u₃ := posLift hp hd (by omega)
      have u₄ := posLift hp he hm.2
      exact Or.inr (by unfold Linear; omega)
  · have hl : Q < 3*t := by omega
    have q₀ := longStep hp ha hb h₀ hl hu
    have q₁ := longStep hp hb hc h₁ hl hu
    have q₂ := longStep hp hc hd h₂ hl hu
    have q₃ := longStep hp hd he h₃ hl hu
    have hm : a+e = 2*c := by omega
    exact ⟨(midpoint hp ha hc he hm).1, Or.inr (by unfold Linear; omega)⟩

/-- For one row J, let T be the total excess of all the other rows. -/
theorem weightBin {η p a c e T J : Int}
    (ha : a < p+η) (he : e < p+η) (hc : p ≤ c)
    (ht : 0 ≤ T) (hs : J+T = a+e-2*c) : J < 2*η := by
  omega

end FiveTerms
#print axioms FiveTerms.shortStep
#print axioms FiveTerms.longStep
#print axioms FiveTerms.midpoint
#print axioms FiveTerms.circle
#print axioms FiveTerms.weightBin
