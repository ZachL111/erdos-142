/-
Supplement for the proof of Lemma 3. The state can include the starting
torus point and the whole bit prefix. A test is evaluated before the next
bit. At a forced state at most one branch can extend to an accepted leaf.
The analytic argument producing this property is in the manuscript.
-/
namespace Cuts
variable {S : Type} (step : S → Bool → S) (good forced : S → Bool)

/-- At least one accepted completion exists. -/
def live : Nat → S → Prop
  | 0, x => good x = true
  | n+1, x =>
      live n (step x false) ∨ live n (step x true)

/-- Sum of 2^(number of forced tests) over accepted completions. -/
def mass : Nat → S → Nat
  | 0, x => if good x then 1 else 0
  | n+1, x =>
      (if forced x then 2 else 1) *
        (mass n (step x false) + mass n (step x true))

/-- Require the forcing property at every prefix. -/
def valid : Nat → S → Prop
  | 0, _ => True
  | n+1, x =>
      valid n (step x false) ∧ valid n (step x true) ∧
      (forced x = true →
        ¬ (live step good n (step x false) ∧ live step good n (step x true)))

theorem emptyMass (n : Nat) (x : S) (h : ¬ live step good n x) :
    mass step good forced n x = 0 := by
  induction n generalizing x with
  | zero => simp [live] at h; simp [mass, h]
  | succ n ih =>
    simp only [live, not_or] at h
    simp only [mass, ih _ h.1, ih _ h.2, Nat.add_zero, Nat.mul_zero]

/-- Dividing by 2^n gives E[1_good · 2^H] ≤ 1 for any starting state. -/
theorem binaryBound (n : Nat) (x : S) (h : valid step good forced n x) :
    mass step good forced n x ≤ 2^n := by
  induction n generalizing x with
  | zero => cases h₀ : good x <;> simp [mass, h₀]
  | succ n ih =>
    obtain ⟨left, right, test⟩ := h
    have a := ih _ left
    have b := ih _ right
    rw [mass, Nat.pow_succ]
    cases h₀ : forced x with
    | false => simp; omega
    | true =>
      have z := test h₀
      by_cases l : live step good n (step x false)
      · have r := emptyMass step good forced n (step x true) (fun y => z ⟨l,y⟩)
        simp only [if_true, r, Nat.add_zero]
        omega
      · have r := emptyMass step good forced n (step x false) l
        simp only [if_true, r, Nat.zero_add]
        omega

#print axioms emptyMass
#print axioms binaryBound
end Cuts
