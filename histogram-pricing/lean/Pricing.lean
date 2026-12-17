import Init

/-!
Finite algebra of recursive histogram pricing.

The leaf and branch information inequalities are inputs. This file proves
the repeated-charge bound by induction on the whole recursion, checks
finite complementary slackness, and tracks signs in the final price.
-/

open Std Lean.Grind
namespace HistogramPricing
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A maximal violation on I gives the product cap on every disjoint
    surviving J. Here hit, both are the normalized masses of I and I∪J.
    The factors u,v are the respective products on I and J. -/
theorem residual_cap {hit both u v conditional : R}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (violation : u < hit)
    (maximal : both ≤ u*v) (ratio : hit*conditional = both) :
    conditional ≤ v := by
  have step := OrderedRing.mul_le_mul_of_nonneg_right
    (show u ≤ hit by grind) hv
  by_cases h : conditional ≤ v
  · exact h
  · have := OrderedRing.mul_lt_mul_of_pos_left
      (show v < conditional by grind) (show 0 < hit by grind)
    grind

/-- Nonnegative slack in the active-constraint calculation. The list
    indexes possible marks, r their weights, and d their derivatives
    before subtracting the simplex multiplier 1. -/
theorem weight_bound {α : Type} (xs : List α) (r d : α → R)
    (hw : ∀ i ∈ xs, 0 ≤ r i ∧ d i ≤ 1) :
    (xs.map (fun i => r i*d i)).sum ≤ (xs.map r).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := hw i (by simp)
    have hi' := OrderedRing.mul_le_mul_of_nonneg_left hi.2 hi.1
    have rest := ih (by
      intro j hj
      exact hw j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Equality of the two totals forces equality at each positive weight. -/
theorem active_constraints {α : Type} (xs : List α) (r d : α → R)
    (hw : ∀ i ∈ xs, 0 ≤ r i ∧ d i ≤ 1)
    (eq : (xs.map (fun i => r i*d i)).sum = (xs.map r).sum) :
    ∀ i ∈ xs, 0 < r i → d i = 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := hw i (by simp)
    have hi' := OrderedRing.mul_le_mul_of_nonneg_left hi.2 hi.1
    have hxs : ∀ j ∈ xs, 0 ≤ r j ∧ d j ≤ 1 := by
      intro j hj
      exact hw j (by simp [hj])
    have rest := weight_bound xs r d hxs
    simp only [List.map_cons, List.sum_cons] at eq
    have tailEq : (xs.map (fun j => r j*d j)).sum = (xs.map r).sum := by grind
    intro j hj hjp
    rcases List.mem_cons.mp hj with h | h
    · subst j
      by_cases hd : d i = 1
      · exact hd
      · have := OrderedRing.mul_lt_mul_of_pos_left
          (show d i < 1 by grind) hjp
        grind
    · exact ih hxs tailEq j h hjp

/-- The posterior mark probabilities have the desired marginal weights. -/
theorem mark_weight {r d : R}
    (hr : 0 ≤ r) (tight : 0 < r → d = 1) :
    r*d = r := by
  by_cases h : 0 < r
  · rw [tight h]
    grind
  · have : r = 0 := by grind
    rw [this]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Log coordinates at one selected leaf mark. xCost is the price
    of its target, w is log of the product of observer weights (with
    the scale included), r is log of the mark probability, and z is
    log of the partition function. -/
theorem leaf_saving (xCost w r z : R) :
    (xCost-w)-(xCost-r) + (-(r-w-z)) = z := by
  grind

/-- The indices are depth budget, normalized deficit, signed saving,
    choice entropy, other error, and total mass of labels created.
    A branch pays for recording only the births in its left subtree.
    The variable z is the uniform disclosure cost per unit mass. -/
inductive Account (z : R) : R → R → R → R → R → R → Prop
  | leaf {d f g h e a : R} (hd : 0 ≤ d) (ha : 0 ≤ a)
      (bound : f ≤ g+h+e) : Account z d f g h e a
  | branch {d f f₁ f₂ g₁ g₂ h₁ h₂ e₁ e₂ a₁ a₂ g e a : R}
      (hd : 0 ≤ d) (ha : 0 ≤ a) (hg : 0 ≤ g)
      (bound : f ≤ f₁+f₂+e+z*a₁)
      (left : Account z d f₁ g₁ h₁ e₁ a₁)
      (right : Account z d f₂ g₂ h₂ e₂ a₂) :
      Account z (d+1) f (g₁+g₂+g) (h₁+h₂) (e₁+e₂+e) (a₁+a₂+a)

/-- Summing the tree inequalities costs at most depth times mass
    times the disclosure cost, with no sign condition on leaf savings. -/
theorem recursive_bound {z d f g h e a : R}
    (hz : 0 ≤ z) (tree : Account z d f g h e a) :
    0 ≤ a ∧ f ≤ g+h+e+d*z*a := by
  induction tree with
  | leaf hd ha bound =>
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd hz) ha
    exact ⟨ha, by grind⟩
  | branch hd ha hg bound _ _ ih₁ ih₂ =>
    have := OrderedRing.mul_nonneg hz ih₂.1
    have := OrderedRing.mul_nonneg hz ha
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd hz) ha
    constructor <;> grind

/-- Subtracting the decorated partition entropy, and then forgetting
    injective colors and merge histories. The entropy inequality on
    decorations is a separate hypothesis. -/
theorem remove_decoration {marked plain choices coarse tag seed : R}
    (chain : choices+seed = coarse+tag)
    (entropy : tag ≤ marked-plain) :
    plain-coarse ≤ marked-choices-seed := by
  grind

/-- The final normalized estimate. All histogram and total-correlation
    terms are divided by the sample count. The occurrence price P is
    taken at the smaller scale. The term A measures the scale change,
    and the term B bounds the addition of target noise. -/
theorem finish
    {F P A B T colored E H G L J C raw seed loss Rnd opt D : R}
    (target : P-A-B-F ≤ colored)
    (deficit : F ≤ G+H+E)
    (telescopes : G = P-L)
    (adjust : J ≤ L+C)
    (project : T ≤ J-H-seed)
    (erase : colored ≤ raw+seed+loss)
    (rounding : opt ≤ T+Rnd)
    (total : A+B+E+C+loss+Rnd ≤ D) :
    opt ≤ raw+D := by
  grind

/-- Joint occurrence at scale s gives a pointwise comparison after
    coarsening at s times a factor at least one. Inputs are logs. -/
theorem coarsening_price {m d k u p : R}
    (hd : 0 ≤ d) (hk : 1 ≤ k)
    (cap : p ≤ 1+(k-1)*m+u) :
    -(k*(m+d)+u) ≤ 1-(m+d+p) := by
  have := OrderedRing.mul_nonneg (show 0 ≤ k-1 by grind) hd
  grind

#print axioms residual_cap
#print axioms weight_bound
#print axioms active_constraints
#print axioms mark_weight
#print axioms leaf_saving
#print axioms recursive_bound
#print axioms remove_decoration
#print axioms finish
#print axioms coarsening_price
end HistogramPricing


namespace HistogramPricing
/-!
The reverse decoding step uses only nonnegative integer counts. List
order is chronological, so the consumption of the first record can be
read from later birth counts. The one-coordinate decoder includes the
side information supplied for that type.
-/

structure Record where
  noisyLive : Nat
  consumed : List Nat → Nat
  readCode : Nat → Nat

def decode : List Record → List Nat
  | [] => []
  | r :: rows =>
    let later := decode rows
    r.readCode (r.noisyLive + r.consumed later) :: later

/-- One local reconstruction identity and one local decoding assumption
    for each type, including types with no live occurrences. -/
inductive Consistent : List Record → List Nat → Prop
  | empty : Consistent [] []
  | step {r : Record} {rows : List Record} {later : List Nat}
      {birth noise : Nat}
      (mass : r.noisyLive + r.consumed later = birth + noise)
      (code : r.readCode (birth + noise) = birth)
      (rest : Consistent rows later) :
      Consistent (r::rows) (birth::later)

/-- The local identities suffice for a single joint decoder. -/
theorem reverse_decoding {rows : List Record} {births : List Nat}
    (ok : Consistent rows births) : decode rows = births := by
  induction ok with
  | empty => rfl
  | step mass code _ ih =>
    simp only [decode, ih, mass, code]

#print axioms reverse_decoding
end HistogramPricing
