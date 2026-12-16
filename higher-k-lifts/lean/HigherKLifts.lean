import Init

namespace HigherKLifts

/-!
# Selected Standalone Lean 4.33.1 Checks for Higher-k Progression-Free Lifts

Mathlib-free verification of:
1. Stage 1 (D = 1): Matched-knot exact-affine linearity identity at theta = 1,
   position-symmetry first-moment cancellation, and column-binning energy bound.
2. Stage 2 & Stage 3 (D = 2, 4): Two-sided dual contradiction, monotone
   mixed-(u_2 + u_3) linearity, exact operator half-L^1 norms, lifting thresholds,
   and Fine-Wilf overlap bounds.
3. Stage 4 (D = 8): Exclusion of |m_2| >= 2 on [0, 1/128), divisibility-order
   reduction, and kernel-checked Howell normal form closure and span containment
   over Z/16Z (k = 23, 24, 25; 1,048,576 words) and Z/27Z (k = 29, 30, 31;
   59,049 words per residue family).
4. Stage 5 (D = 16): Mod-17 Frobenius binomial identity
   (Delta^17 v)_i = v_{i+17} - v_i (mod 17), connected-component rank bound
   c >= r - t, 17-symmetry of component unions, and exhaustive enumeration of
   all 13 violating (k, t, r) triples across k in {21, 23, 25, 27, 29, 31}.
5. Master Table: Zero-Classical.choice exact rational atanh enclosures
   certifying all 20 new records (k = 12 and k = 14..32) and strict improvement
   over every prior Donahue (16 December 2026) record, with constructive
   monotone transfer theorems.
-/

/-! ## 1. Stage 1 (D = 1): Matched-Knot Quadratic Cancellation and Exact Affineness -/

/-- Sum of `f 0 + f 1 + ... + f (k - 1)` over `Int`. -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intSum f k + f k

/-- Single-term quadratic expansion isolating `a^2`, `a*b`, `b^2`, and affine terms. -/
private theorem quad_term_expand (wn nn a b d : Int) :
    wn * (a + b * nn + d) * (a + b * nn + d) - nn * nn * wn * (b * b) =
    wn * (a * a) + 2 * (nn * wn) * (a * b) + 2 * (wn * d) * a
      + 2 * (nn * wn * d) * b + wn * d * d := by
  have hsq : (a + b * nn + d) * (a + b * nn + d) =
      (a + b * nn) * (a + b * nn) + 2 * ((a + b * nn) * d) + d * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc1 : d * (a + b * nn + d) = d * (a + b * nn) + d * d := Int.mul_add d (a + b * nn) d
    have hc2 : d * (a + b * nn) = (a + b * nn) * d := Int.mul_comm _ _
    rw [hc1, hc2]
    omega
  have hx2 : (a + b * nn) * (a + b * nn) =
      a * a + 2 * (a * (b * nn)) + (b * nn) * (b * nn) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc2 : (b * nn) * a = a * (b * nn) := Int.mul_comm _ _
    rw [hc2]
    omega
  have h1 : wn * (a + b * nn + d) * (a + b * nn + d) =
      wn * ((a + b * nn + d) * (a + b * nn + d)) := Int.mul_assoc _ _ _
  rw [h1, hsq, hx2]
  simp only [Int.mul_add, Int.add_mul]
  have hm1 : wn * ((b * nn) * (b * nn)) = nn * nn * wn * (b * b) := by
    have hb1 : (b * nn) * (b * nn) = (nn * nn) * (b * b) := by
      rw [Int.mul_assoc, Int.mul_left_comm nn b nn, ← Int.mul_assoc b b (nn * nn),
          Int.mul_comm (b * b) (nn * nn)]
    rw [hb1, ← Int.mul_assoc, Int.mul_comm wn (nn * nn)]
  have hm2 : wn * (2 * (a * (b * nn))) = 2 * (nn * wn) * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm wn 2, Int.mul_assoc 2 wn (a * (b * nn))]
    have hinner : wn * (a * (b * nn)) = (nn * wn) * (a * b) := by
      rw [← Int.mul_assoc a b nn, Int.mul_comm (a * b) nn, ← Int.mul_assoc wn nn (a * b),
          Int.mul_comm wn nn]
    rw [hinner, ← Int.mul_assoc]
  have hm3 : wn * (2 * (a * d)) = 2 * (wn * d) * a := by
    rw [← Int.mul_assoc, Int.mul_comm wn 2, Int.mul_assoc 2 wn (a * d),
        Int.mul_comm a d, ← Int.mul_assoc wn d a, ← Int.mul_assoc]
  have hm4 : wn * (2 * (b * nn * d)) = 2 * (nn * wn * d) * b := by
    rw [← Int.mul_assoc, Int.mul_comm wn 2, Int.mul_assoc 2 wn (b * nn * d)]
    have hinner : wn * (b * nn * d) = (nn * wn * d) * b := by
      rw [Int.mul_comm b nn, Int.mul_assoc nn b d, Int.mul_comm b d,
          ← Int.mul_assoc nn d b, ← Int.mul_assoc wn (nn * d) b,
          ← Int.mul_assoc wn nn d, Int.mul_comm wn nn]
    rw [hinner, ← Int.mul_assoc]
  have hm5 : wn * (d * d) = wn * d * d := (Int.mul_assoc wn d d).symm
  rw [hm1, hm2, hm3, hm4, hm5]
  omega

/-- Exact expansion of the Stage-1 quadratic-augmented form minus `eta * b^2`:
    `sum_{i<k} w_i (a + b*i + u_i - h)^2 - (sum_{i<k} i^2 w_i) * b^2`
    identically cancels the `b^2` term and isolates the `a^2`, `a*b`, and affine terms. -/
theorem stage1_quad_expansion (k : Nat) (w u : Nat → Int) (a b h : Int) :
    intSum (fun i => w i * (a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h)) k
      - intSum (fun i => (i : Int) * (i : Int) * w i) k * (b * b) =
    intSum w k * (a * a)
      + 2 * intSum (fun i => (i : Int) * w i) k * (a * b)
      + 2 * intSum (fun i => w i * (u i - h)) k * a
      + 2 * intSum (fun i => (i : Int) * w i * (u i - h)) k * b
      + intSum (fun i => w i * (u i - h) * (u i - h)) k := by
  induction k with
  | zero =>
    simp [intSum]
  | succ n ih =>
    simp only [intSum]
    have h1 : a + b * (n : Int) + u n - h = a + b * (n : Int) + (u n - h) := by omega
    have hstep := quad_term_expand (w n) (n : Int) a b (u n - h)
    rw [← h1] at hstep
    have hmul_add_all :
        (intSum w n + w n) * (a * a)
          + 2 * (intSum (fun i => (i : Int) * w i) n + (n : Int) * w n) * (a * b)
          + 2 * (intSum (fun i => w i * (u i - h)) n + w n * (u n - h)) * a
          + 2 * (intSum (fun i => (i : Int) * w i * (u i - h)) n + (n : Int) * w n * (u n - h)) * b
          + (intSum (fun i => w i * (u i - h) * (u i - h)) n + w n * (u n - h) * (u n - h)) =
        (intSum w n * (a * a)
          + 2 * intSum (fun i => (i : Int) * w i) n * (a * b)
          + 2 * intSum (fun i => w i * (u i - h)) n * a
          + 2 * intSum (fun i => (i : Int) * w i * (u i - h)) n * b
          + intSum (fun i => w i * (u i - h) * (u i - h)) n)
        + (w n * (a * a)
          + 2 * ((n : Int) * w n) * (a * b)
          + 2 * (w n * (u n - h)) * a
          + 2 * ((n : Int) * w n * (u n - h)) * b
          + w n * (u n - h) * (u n - h)) := by
      simp only [Int.mul_add, Int.add_mul]
      omega
    have hlhs :
        (intSum (fun i => w i * (a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h)) n
          + w n * (a + b * (n : Int) + u n - h) * (a + b * (n : Int) + u n - h))
        - (intSum (fun i => (i : Int) * (i : Int) * w i) n + (n : Int) * (n : Int) * w n) * (b * b) =
        (intSum (fun i => w i * (a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h)) n
          - intSum (fun i => (i : Int) * (i : Int) * w i) n * (b * b))
        + (w n * (a + b * (n : Int) + u n - h) * (a + b * (n : Int) + u n - h)
          - (n : Int) * (n : Int) * w n * (b * b)) := by
      rw [Int.add_mul]
      omega
    rw [hlhs, ih, hstep, hmul_add_all]

/-- Exact Stage-1 cell affineness at `theta = 1` (Theorem 2.1, Step 2):
    when `sum w_i = 0` and `sum i * w_i = 0`, subtracting `eta * b^2` cancels
    all quadratic terms (`a^2`, `ab`, `b^2`) identically, leaving an affine
    function of `(a, b)` on every knot cell with zero convexity gap. -/
theorem stage1_exact_affine_theta1 (k : Nat) (w u : Nat → Int) (a b h : Int)
    (hw0 : intSum w k = 0)
    (hw1 : intSum (fun i => (i : Int) * w i) k = 0) :
    intSum (fun i => w i * (a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h)) k
      - intSum (fun i => (i : Int) * (i : Int) * w i) k * (b * b) =
    2 * intSum (fun i => w i * (u i - h)) k * a
      + 2 * intSum (fun i => (i : Int) * w i * (u i - h)) k * b
      + intSum (fun i => w i * (u i - h) * (u i - h)) k := by
  rw [stage1_quad_expansion, hw0, hw1]
  omega

/-- Helper: peel off the first term of `intSum`. -/
private theorem intSum_succ_head (g : Nat → Int) :
    ∀ m : Nat, intSum g (m + 1) = g 0 + intSum (fun i => g (i + 1)) m := by
  intro m
  induction m with
  | zero => simp [intSum]
  | succ r ihr =>
    change intSum g (r + 1) + g (r + 1) = g 0 + (intSum (fun i => g (i + 1)) r + g (r + 1))
    rw [ihr]
    omega

/-- Helper: index reversal leaves `intSum` invariant. -/
private theorem intSum_reverse_aux (f : Nat → Int) :
    ∀ m n : Nat, intSum (fun i => f (n + i)) m = intSum (fun i => f (n + (m - 1 - i))) m := by
  intro m
  induction m with
  | zero =>
    intro n
    simp [intSum]
  | succ m ih =>
    intro n
    rw [intSum_succ_head (fun i => f (n + i)) m]
    have hshift :
        intSum (fun i => f (n + (i + 1))) m = intSum (fun i => f ((n + 1) + i)) m := by
      have hfun : (fun i => f (n + (i + 1))) = (fun i => f ((n + 1) + i)) := by
        funext i
        have : n + (i + 1) = (n + 1) + i := by omega
        rw [this]
      rw [hfun]
    rw [hshift, ih (n + 1)]
    have hright :
        intSum (fun i => f (n + (m - i))) (m + 1) =
        intSum (fun i => f ((n + 1) + (m - 1 - i))) m + f (n + 0) := by
      simp only [intSum]
      have hlast : m - m = 0 := by omega
      rw [hlast]
      have hprefix : ∀ r, r ≤ m →
          intSum (fun i => f (n + (m - i))) r =
          intSum (fun i => f ((n + 1) + (m - 1 - i))) r := by
        intro r hr
        induction r with
        | zero => rfl
        | succ s ihs =>
          simp only [intSum]
          rw [ihs (by omega)]
          have heq : n + (m - s) = (n + 1) + (m - 1 - s) := by omega
          rw [heq]
      rw [hprefix m (Nat.le_refl m)]
    have hnorm :
        (fun i => f (n + (m + 1 - 1 - i))) = (fun i => f (n + (m - i))) := by
      funext i
      have : m + 1 - 1 - i = m - i := by omega
      rw [this]
    rw [hnorm, hright]
    omega

/-- Helper: `intSum (f + g) = intSum f + intSum g`. -/
private theorem intSum_add (f g : Nat → Int) (k : Nat) :
    intSum (fun i => f i + g i) k = intSum f k + intSum g k := by
  induction k with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    omega

/-- Helper: `intSum (c * f) = c * intSum f`. -/
private theorem intSum_const_mul (c : Int) (f : Nat → Int) (k : Nat) :
    intSum (fun i => c * f i) k = c * intSum f k := by
  induction k with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih, Int.mul_add]

/-- Helper: `intSum` depends only on indices `i < k`. -/
private theorem intSum_congr (f g : Nat → Int) (k : Nat)
    (h : ∀ i, i < k → f i = g i) : intSum f k = intSum g k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Position symmetry `w_{k-1-i} = w_i` with `sum w_i = 0` automatically forces
    the first moment `sum i * w_i = 0` (Theorem 2.1, Step 2). -/
theorem stage1_symmetric_first_moment (k : Nat) (w : Nat → Int)
    (hsym : ∀ i, i < k → w (k - 1 - i) = w i)
    (hw0 : intSum w k = 0) :
    intSum (fun i => (i : Int) * w i) k = 0 := by
  cases k with
  | zero => simp [intSum]
  | succ m =>
    have hrev := intSum_reverse_aux (fun i => (i : Int) * w i) (m + 1) 0
    have h0 : intSum (fun i => (i : Int) * w i) (m + 1) =
              intSum (fun i => ((m - i : Nat) : Int) * w i) (m + 1) := by
      have hL : intSum (fun i => (i : Int) * w i) (m + 1) =
                intSum (fun i => ((0 + i : Nat) : Int) * w (0 + i)) (m + 1) :=
        intSum_congr _ _ (m + 1) (fun i _ => by simp)
      have hR : intSum (fun i => ((0 + (m + 1 - 1 - i) : Nat) : Int) * w (0 + (m + 1 - 1 - i))) (m + 1) =
                intSum (fun i => ((m - i : Nat) : Int) * w i) (m + 1) := by
        apply intSum_congr
        intro i hi
        have hidx : 0 + (m + 1 - 1 - i) = m - i := by omega
        rw [hidx]
        have hs := hsym i hi
        have hkm : m + 1 - 1 - i = m - i := by omega
        rw [hkm] at hs
        rw [hs]
      rw [hL, hrev, hR]
    have hsum :
        intSum (fun i => (i : Int) * w i) (m + 1) +
        intSum (fun i => ((m - i : Nat) : Int) * w i) (m + 1) =
        (m : Int) * intSum w (m + 1) := by
      rw [← intSum_add, ← intSum_const_mul]
      apply intSum_congr
      intro i hi
      have hcast : ((i : Int) + ((m - i : Nat) : Int)) = (m : Int) := by omega
      rw [← Int.add_mul, hcast]
    rw [hw0, Int.mul_zero] at hsum
    omega

/-- Stage-1 column-binning energy bound (Theorem 2.1, Step 3):
    if each coordinate `j < d` obeys the global curvature inequality `eta * b_j^2 <= F_j`
    and the box confinement forces `sum_{j<d} F_j <= k * eps`, then
    `eta * sum_{j<d} b_j^2 <= k * eps`, and when `eta >= 0`, every single coordinate
    `j0 < d` satisfies `eta * b_{j0}^2 <= k * eps`. -/
theorem stage1_box_energy_bound (d : Nat) (eta k eps : Int) (b F : Nat → Int)
    (hcurv : ∀ j, j < d → eta * (b j * b j) ≤ F j)
    (hbox : intSum F d ≤ k * eps)
    (heta : 0 ≤ eta) :
    eta * intSum (fun j => b j * b j) d ≤ k * eps ∧
    ∀ j0, j0 < d → eta * (b j0 * b j0) ≤ k * eps := by
  have hsum_le : ∀ n, n ≤ d →
      eta * intSum (fun j => b j * b j) n ≤ intSum F n := by
    intro n hn
    induction n with
    | zero => simp [intSum]
    | succ m ih =>
      simp only [intSum]
      rw [Int.mul_add]
      have h1 := ih (by omega)
      have h2 := hcurv m (by omega)
      omega
  have htot : eta * intSum (fun j => b j * b j) d ≤ k * eps :=
    Int.le_trans (hsum_le d (Nat.le_refl d)) hbox
  refine ⟨htot, ?_⟩
  intro j0 hj0
  have hsq_nonneg : ∀ x : Int, 0 ≤ x * x := by
    intro x
    match Int.decLe 0 x with
    | isTrue h =>
      have := Int.mul_le_mul_of_nonneg_left h h
      rw [Int.mul_zero] at this
      exact this
    | isFalse h =>
      have hneg : 0 ≤ -x := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hneg hneg
      rw [Int.mul_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
      exact hmul
  have hnonneg : ∀ n, 0 ≤ intSum (fun j => b j * b j) n := by
    intro n
    induction n with
    | zero => simp [intSum]
    | succ m ih =>
      simp only [intSum]
      have hsq : 0 ≤ b m * b m := hsq_nonneg (b m)
      omega
  have hsingle : ∀ n, j0 < n → b j0 * b j0 ≤ intSum (fun j => b j * b j) n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro h
      simp only [intSum]
      match Nat.decEq j0 m with
      | isTrue heq =>
        rw [heq]
        have := hnonneg m
        omega
      | isFalse hne =>
        have hlt : j0 < m := by omega
        have h1 := ih hlt
        have hsq : 0 ≤ b m * b m := hsq_nonneg (b m)
        omega
  have hmul : eta * (b j0 * b j0) ≤ eta * intSum (fun j => b j * b j) d :=
    Int.mul_le_mul_of_nonneg_left (hsingle d hj0) heta
  exact Int.le_trans hmul htot

/-! ## 2. Stage 2 & Stage 3: Two-Sided Duals, Monotone Mixed Linearity, and Exact Operators -/

/-- Exact integer two-sided dual contradiction (Theorem 3.2):
    if `L_i <= y_i < U_i` on every coordinate `0 <= i < k` and `sum_{w_i > 0} w_i > 0`,
    then `sum w_i y_i < sum_{w_i > 0} w_i U_i + sum_{w_i <= 0} w_i L_i`.
    Hence any dual with `sum_{w_i > 0} w_i U_i - sum_{w_i < 0} (-w_i) L_i <= sum w_i e_i`
    contradicts `sum w_i y_i = sum w_i e_i`. -/
theorem twosided_dual_strict_bound (k : Nat) (w y L U : Nat → Int)
    (hL : ∀ i, i < k → L i ≤ y i)
    (hU : ∀ i, i < k → y i < U i)
    (hpos : 0 < intSum (fun i => if w i > 0 then w i else 0) k) :
    intSum (fun i => w i * y i) k <
    intSum (fun i => if w i > 0 then w i * U i else w i * L i) k := by
  have hle : ∀ n, n ≤ k →
      intSum (fun i => w i * y i) n + intSum (fun i => if w i > 0 then w i else 0) n ≤
      intSum (fun i => if w i > 0 then w i * U i else w i * L i) n := by
    intro n hn
    induction n with
    | zero =>
      simp [intSum]
    | succ m ih =>
      simp only [intSum]
      have ihm := ih (by omega)
      have hLm := hL m (by omega)
      have hUm := hU m (by omega)
      by_cases hw : w m > 0
      · simp only [hw, ite_true]
        have hstep : w m * y m + w m ≤ w m * U m := by
          have h1 : y m + 1 ≤ U m := by omega
          have h2 : w m * (y m + 1) ≤ w m * U m := Int.mul_le_mul_of_nonneg_left h1 (by omega)
          rw [Int.mul_add, Int.mul_one] at h2
          exact h2
        omega
      · simp only [hw, ite_false]
        have hstep : w m * y m ≤ w m * L m := by
          have hneg : 0 ≤ -w m := by omega
          have h1 : (-w m) * L m ≤ (-w m) * y m := Int.mul_le_mul_of_nonneg_left hLm hneg
          rw [Int.neg_mul, Int.neg_mul] at h1
          omega
        omega
  have hfull := hle k (Nat.le_refl k)
  omega

/-- Monotone mixed-`(u_2 + u_3)` exclusion linearity (Theorem 4.1 Part 3 and Theorem 5.1 Part 3):
    checking `alpha_2 >= 0`, `alpha_3 >= 0`, and `alpha_2 + alpha_3 >= capW` excludes ALL
    nonzero integer multiples `m_2 * u_2 + m_3 * u_3` (`|m_2|, |m_3| >= 1`) simultaneously. -/
theorem monotone_mixed_exclusion_linearity
    {alpha2 alpha3 capW m2 m3 : Int}
    (ha2 : 0 ≤ alpha2) (ha3 : 0 ≤ alpha3)
    (hsum : capW ≤ alpha2 + alpha3)
    (hm2 : 1 ≤ m2) (hm3 : 1 ≤ m3) :
    capW ≤ m2 * alpha2 + m3 * alpha3 := by
  have h2 : alpha2 ≤ m2 * alpha2 := by
    have := Int.mul_le_mul_of_nonneg_right hm2 ha2
    rw [Int.one_mul] at this
    exact this
  have h3 : alpha3 ≤ m3 * alpha3 := by
    have := Int.mul_le_mul_of_nonneg_right hm3 ha3
    rw [Int.one_mul] at this
    exact this
  omega

/-- Exact integer polynomial multiplication over `List Int`. -/
def polyMul (a b : List Int) : List Int :=
  match a with
  | [] => []
  | c :: cs =>
    let headTerm := b.map (fun x => c * x)
    let tailTerm := 0 :: polyMul cs b
    let rec addLists : List Int → List Int → List Int
      | [], ys => ys
      | xs, [] => xs
      | x :: xs, y :: ys => (x + y) :: addLists xs ys
    addLists headTerm tailTerm

/-- Exact `d`-th finite difference polynomial `(z - 1)^d`. -/
def diffPoly : Nat → List Int
  | 0 => [1]
  | d + 1 => polyMul (diffPoly d) [-1, 1]

def phi2 : List Int := [1, 1]
def phi3 : List Int := [1, 1, 1]
def phi5 : List Int := [1, 1, 1, 1, 1]

def polySum (p : List Int) : Int := p.foldl (· + ·) 0
def polyPosSum (p : List Int) : Int := p.foldl (fun acc x => if x > 0 then acc + x else acc) 0

/-- Exact kernel verification of all cyclotomic-difference operator half-`L^1` norms
    used in Stages 2, 3, and 4:
    `L(D^3) = 4`, `L(Q_4) = 4`, `L(Q_4 * D) = 7`, `L(Phi_2 * D^5) = 10`,
    `L(Q_{2,3,5}) = 57`, `L(Q_{2,3}) = 84`, `L(Q_2) = 126`, `L(D^9) = 256`. -/
theorem operator_half_l1_norms_exact :
    let d3 := diffPoly 3
    let d5 := diffPoly 5
    let d9 := diffPoly 9
    let q4 := polyMul (polyMul phi2 phi3) (diffPoly 4)
    let q4d := polyMul (polyMul phi2 phi3) d5
    let p2d5 := polyMul phi2 d5
    let q8_2 := polyMul phi2 d9
    let q8_23 := polyMul phi3 q8_2
    let q8_235 := polyMul phi5 q8_23
    polySum d3 = 0 ∧ polyPosSum d3 = 4 ∧
    polySum q4 = 0 ∧ polyPosSum q4 = 4 ∧
    polySum q4d = 0 ∧ polyPosSum q4d = 7 ∧
    polySum p2d5 = 0 ∧ polyPosSum p2d5 = 10 ∧
    polySum q8_235 = 0 ∧ polyPosSum q8_235 = 57 ∧
    polySum q8_23 = 0 ∧ polyPosSum q8_23 = 84 ∧
    polySum q8_2 = 0 ∧ polyPosSum q8_2 = 126 ∧
    polySum d9 = 0 ∧ polyPosSum d9 = 256 := by
  decide

/-- Exact kernel verification of Fine-Wilf overlap at Stage 2 (`{1, 2, 3, 5}`),
    all sum-of-squares lifting thresholds, and lift moduli. -/
theorem lifting_thresholds_and_moduli_exact :
    ([1, 2, 3, 5].all (fun p1 =>
      [1, 2, 3, 5].all (fun p2 => p1 + p2 - Nat.gcd p1 p2 ≤ 11))) = true ∧
    (2 * 2 + 1) + 1 * (2 + 1) = 8 ∧
    (2 * 2 + 1) + (1 + 2) * (2 + 1) = 14 ∧
    (2 * 2 + 1) + (1 + 2 + 4) * (2 + 1) = 26 ∧
    (2 * 4 + 1) + 1 * (4 + 1) = 14 ∧
    (2 * 4 + 1) + (1 + 2) * (4 + 1) = 24 ∧
    (2 * 4 + 1) + (1 + 2) * (4 + 1) + 2 = 26 ∧
    (2 * 8 + 1) + 1 * (8 + 1) = 26 ∧
    Nat.lcm 4 (Nat.lcm 3 5) = 60 ∧
    Nat.lcm 16 9 = 144 ∧
    Nat.lcm 60 7 = 420 ∧
    Nat.lcm 420 8 = 840 := by
  decide

/-! ## 3. Stage 4 (D = 8): U_max = 1/128 Exclusion and Exact Howell Modular Bases -/

/-- Exact signed 9th finite difference `(Delta^9 x)_0 = sum_{j=0}^9 (-1)^{9-j} C(9, j) x_j`. -/
def delta9Val (x : Nat → Int) : Int :=
  -x 0 + 9 * x 1 - 36 * x 2 + 84 * x 3 - 126 * x 4
    + 126 * x 5 - 84 * x 6 + 36 * x 7 - 9 * x 8 + x 9

/-- Constructive exclusion of `|m_2| >= 2` on `[0, 1/128)` at Stage 4 (`D = 8`, `m = 16`,
    Theorem 5.1 Part 1, zero `Classical.choice`): scaling by `256 * S` maps
    `x_j in [0, 1/128)` to `0 <= X_j < 2 * S`. Then `|Delta^9 X_0| < 512 * S`, forcing any
    integer `m_2` with `|Delta^9 X_0| = 256 * S * |m_2|` to lie in `{-1, 0, 1}`. -/
theorem stage4_m16_excludes_higher_m2 (S : Int) (hS : 0 < S) (X : Nat → Int)
    (hlo : ∀ j, j < 10 → 0 ≤ X j)
    (hhi : ∀ j, j < 10 → X j < 2 * S)
    (m2 : Int)
    (heq : delta9Val X = 256 * S * m2 ∨ delta9Val X = -(256 * S * m2)) :
    m2 = -1 ∨ m2 = 0 ∨ m2 = 1 := by
  have h0lo := hlo 0 (by omega); have h0hi := hhi 0 (by omega)
  have h1lo := hlo 1 (by omega); have h1hi := hhi 1 (by omega)
  have h2lo := hlo 2 (by omega); have h2hi := hhi 2 (by omega)
  have h3lo := hlo 3 (by omega); have h3hi := hhi 3 (by omega)
  have h4lo := hlo 4 (by omega); have h4hi := hhi 4 (by omega)
  have h5lo := hlo 5 (by omega); have h5hi := hhi 5 (by omega)
  have h6lo := hlo 6 (by omega); have h6hi := hhi 6 (by omega)
  have h7lo := hlo 7 (by omega); have h7hi := hhi 7 (by omega)
  have h8lo := hlo 8 (by omega); have h8hi := hhi 8 (by omega)
  have h9lo := hlo 9 (by omega); have h9hi := hhi 9 (by omega)
  have hbound_lo : -(512 * S) < delta9Val X := by
    unfold delta9Val
    omega
  have hbound_hi : delta9Val X < 512 * S := by
    unfold delta9Val
    omega
  have hm_lt1 : -(2 * (256 * S)) < 256 * S * m2 := by
    cases heq with
    | inl h => omega
    | inr h => omega
  have hm_lt2 : 256 * S * m2 < 2 * (256 * S) := by
    cases heq with
    | inl h => omega
    | inr h => omega
  have hm_ge : -1 ≤ m2 := by
    match Int.decLe m2 (-2) with
    | isTrue h =>
      have hbad : 256 * S * m2 ≤ 256 * S * (-2) :=
        Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    | isFalse h => omega
  have hm_le : m2 ≤ 1 := by
    match Int.decLe 2 m2 with
    | isTrue h =>
      have hbad : 256 * S * 2 ≤ 256 * S * m2 :=
        Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    | isFalse h => omega
  omega

/-- Divisibility-order identity over `Z/mZ` (Theorem 5.2, zero `Classical.choice`):
    when a Howell pivot `v` divides `m` (`m % v = 0`, `v > 0`) and `o = m / v`,
    we have `o * v = m` (so `(o * v) % m = 0`), and every multiplier `c` decomposes
    uniquely modulo `o` as `c = (c / o) * o + (c % o)` with `c % o < o`. -/
theorem howell_pivot_order_reduction (m v c : Nat)
    (hdvd : m % v = 0) (hm : 0 < m) :
    let o := m / v
    o * v = m ∧ 0 < o ∧ c = (c / o) * o + c % o ∧ c % o < o := by
  dsimp
  have hmul : (m / v) * v = m := by
    have hdiv := Nat.div_add_mod m v
    rw [hdvd, Nat.add_zero] at hdiv
    rw [Nat.mul_comm]
    exact hdiv
  have ho_pos : 0 < m / v := by
    match h0 : m / v with
    | 0 =>
      rw [h0, Nat.zero_mul] at hmul
      omega
    | _ + 1 => exact Nat.succ_pos _
  have hrem := Nat.div_add_mod c (m / v)
  have hlt := Nat.mod_lt c ho_pos
  refine ⟨hmul, ho_pos, ?_, hlt⟩
  rw [Nat.mul_comm (c / (m / v)) (m / v)]
  exact hrem.symm

/-- Exact `O(k)` binomial coefficient `C(n, k)` via the multiplicative recurrence
    `C(n, 0) = 1`, `C(n, k + 1) = C(n, k) * (n - k) / (k + 1)` (exact division at each step). -/
def natChoose (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => natChoose n k * (n - k) / (k + 1)

/-- Exact first nonzero column index of a row over `Z/mZ`. -/
def firstNzCol (row : List Nat) : Option Nat :=
  let rec go (idx : Nat) : List Nat → Option Nat
    | [] => none
    | x :: xs => if x != 0 then some idx else go (idx + 1) xs
  go 0 row

/-- Lightweight structural list helpers (avoids kernel `TR`/`ForIn` reduction overhead
    and keeps kernel `decide` proofs fast and low-memory). -/
def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allL p xs else false

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => if p x then true else anyL p xs

def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapL f xs

def takeL {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeL n xs

def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

def stepList (start step : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: stepList (start + step) step n

/-- Direct index lookup on `List Nat`. -/
def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

/-- Subtract `q * row` from `rem` modulo `m`. -/
def subMulMod (m q : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => ((a + m - (q * b) % m) % m) :: subMulMod m q as bs

/-- Reduce vector `rem` modulo a list of Howell basis rows `(row, pivCol)` over `Z/mZ`. -/
def howellReduce (m : Nat) (rem : List Nat) : List (List Nat × Nat) → Bool
  | [] => allL (fun x => x == 0) rem
  | (row, pc) :: rest =>
    let rVal := nthNat rem pc
    let pv := nthNat row pc
    if pv == 0 || rVal % pv != 0 then false
    else
      let q := rVal / pv
      howellReduce m (subMulMod m q rem row) rest

/-- Check strictly increasing pivot columns and valid pivot divisibility/orders,
    returning `some` list of `(row, pivCol)` pairs if valid. -/
def buildHowellPivots (m L : Nat) (prevPiv : Option Nat) :
    List (List Nat) → List Nat → Option (List (List Nat × Nat))
  | [], [] => some []
  | row :: rows, ordR :: ords =>
    if row.length != L || !(allL (fun x => x < m) row) then none
    else
      match firstNzCol row with
      | none => none
      | some pc =>
        let okInc := match prevPiv with | none => true | some p0 => p0 < pc
        let pv := nthNat row pc
        if !okInc || pv == 0 || m % pv != 0 || ordR != m / pv then none
        else
          match buildHowellPivots m L (some pc) rows ords with
          | none => none
          | some rest => some ((row, pc) :: rest)
  | _, _ => none

/-- Check Howell closure: for each `r`, `orders[r] * basis[r] mod m` reduces to `0`
    using only subsequent basis rows `basis[r+1:]`. -/
def checkHowellClosure (m : Nat) : List (List Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (row, _) :: rest, ordR :: ords =>
    let rem0 := mapL (fun x => (ordR * x) % m) row
    howellReduce m rem0 rest && checkHowellClosure m rest ords
  | _, _ => false

/-- Exact Boolean checker for ALL 4 Howell normal form invariants over `Z/mZ`:
    (1) valid entries in `[0, m)` and strictly increasing pivot columns;
    (2) each pivot `pv` divides `m` and `order = m / pv`;
    (3) Howell closure: `order * basis[r] mod m` reduces to `0` using `basis[r+1:]`;
    (4) span containment: every generator in `gens` reduces to `0` modulo `basis`. -/
def checkHowell (m : Nat) (basis : List (List Nat)) (orders : List Nat)
    (gens : List (List Nat)) : Bool :=
  match basis with
  | [] => false
  | r0 :: _ =>
    match buildHowellPivots m r0.length none basis orders with
    | none => false
    | some bp =>
      checkHowellClosure m bp orders &&
      allL (fun g => howellReduce m (mapL (fun x => x % m) g) bp) gens

/-- Exact binomial-column generators `{(C(i, d) mod m)_{i in ix} : 0 <= d <= 8}`. -/
def binomGens (ix : List Nat) (m : Nat) : List (List Nat) :=
  mapL (fun d => mapL (fun i => natChoose i d % m) ix) (rangeFrom 0 9)

/-- Even indices `< k`. -/
def evenIdx (k : Nat) : List Nat :=
  stepList 0 2 ((k + 1) / 2)

/-- Residue-`r` mod-3 indices `< k`. -/
def res3Idx (k r : Nat) : List Nat :=
  if r >= k then [] else stepList r 3 ((k - 1 - r) / 3 + 1)

def howellBasisM16Full : List (List Nat) :=
  [ [1, 0, 0, 0, 0, 9, 5, 7, 3, 6, 14, 2, 10],
    [0, 1, 0, 0, 0, 11, 8, 10, 0, 5, 0, 4, 0],
    [0, 0, 1, 0, 0, 10, 13, 14, 8, 12, 1, 4, 8],
    [0, 0, 0, 1, 0, 6, 8, 7, 0, 12, 0, 13, 0],
    [0, 0, 0, 0, 1, 13, 15, 11, 6, 14, 2, 10, 15] ]

def howellBasisM27Full : List (List Nat) :=
  [ [1, 0, 0, 1, 3, 6, 10, 15, 21, 1, 9],
    [0, 1, 0, 6, 1, 21, 21, 10, 24, 18, 1],
    [0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18],
    [0, 0, 0, 9, 9, 9, 18, 18, 18, 0, 0] ]

/-- Exact kernel certification of Stage-4 `m = 16` Howell normal forms (Theorem 5.2):
    at `k = 23, 24, 25`, 5 generators with orders `[16, 16, 16, 16, 16]` collapse
    the even-index coset space from `16^9` to `16^5 = 1,048,576` words. -/
theorem stage4_howell_m16_certified :
    let b16_12 := mapL (takeL 12) howellBasisM16Full
    let b16_13 := howellBasisM16Full
    let o16 := [16, 16, 16, 16, 16]
    evenIdx 24 = evenIdx 23 ∧
    checkHowell 16 b16_12 o16 (binomGens (evenIdx 23) 16) = true ∧
    checkHowell 16 b16_13 o16 (binomGens (evenIdx 25) 16) = true ∧
    16 * 16 * 16 * 16 * 16 = 1048576 := by
  decide

/-- Exact kernel certification of Stage-4 `m = 27` Howell normal forms at `k = 29`
    across all 3 residue classes (orders `[27, 27, 27, 3]`, `59,049` words per class). -/
theorem stage4_howell_m27_k29_certified :
    let b27_9 := mapL (takeL 9) howellBasisM27Full
    let b27_10 := mapL (takeL 10) howellBasisM27Full
    let o27 := [27, 27, 27, 3]
    checkHowell 27 b27_10 o27 (binomGens (res3Idx 29 0) 27) = true ∧
    checkHowell 27 b27_10 o27 (binomGens (res3Idx 29 1) 27) = true ∧
    checkHowell 27 b27_9  o27 (binomGens (res3Idx 29 2) 27) = true ∧
    27 * 27 * 27 * 3 = 59049 := by
  decide

/-- Exact kernel certification of Stage-4 `m = 27` Howell normal forms at `k = 30, 31`
    across all 3 residue classes (orders `[27, 27, 27, 3]`, `177,147` words total per length).
    Identical index classes (`res3Idx 30 0 = res3Idx 29 0`, `res3Idx 30 1 = res3Idx 31 1 = res3Idx 29 1`,
    `res3Idx 31 2 = res3Idx 30 2`) are verified by exact list equality. -/
theorem stage4_howell_m27_k30_k31_certified :
    let b27_10 := mapL (takeL 10) howellBasisM27Full
    let b27_11 := howellBasisM27Full
    let o27 := [27, 27, 27, 3]
    res3Idx 30 0 = res3Idx 29 0 ∧
    res3Idx 30 1 = res3Idx 29 1 ∧
    res3Idx 31 1 = res3Idx 29 1 ∧
    res3Idx 31 2 = res3Idx 30 2 ∧
    checkHowell 27 b27_10 o27 (binomGens (res3Idx 30 2) 27) = true ∧
    checkHowell 27 b27_11 o27 (binomGens (res3Idx 31 0) 27) = true ∧
    3 * (27 * 27 * 27 * 3) = 177147 := by
  decide

/-! ## 4. Stage 5 (D = 16): Mod-17 Frobenius Identity and Connected-Component Theorem -/

/-- Exact kernel check of the Frobenius binomial divisibility at prime `p = 17`:
    `C(17, 0) = 1`, `C(17, 17) = 1`, and `17 ∣ C(17, j)` for all `1 <= j <= 16`. -/
theorem mod17_frobenius_binomials :
    natChoose 17 0 = 1 ∧
    natChoose 17 17 = 1 ∧
    (List.range 16).all (fun t => natChoose 17 (t + 1) % 17 == 0) = true := by
  decide

/-- Signed binomial coefficient `(-1)^{17 - j} C(17, j)` of the 17th difference operator. -/
def delta17Coeff (j : Nat) : Int :=
  (if (17 - j) % 2 == 0 then (1 : Int) else (-1 : Int)) * (natChoose 17 j : Int)

def delta17 (v : Nat → Int) (i : Nat) : Int :=
  intSum (fun j => delta17Coeff j * v (i + j)) 18

/-- Mod-17 Frobenius finite-difference congruence (Theorem 6.1):
    for ANY integer sequence `v : Nat -> Int` and ANY index `i`,
    `17 ∣ ((Delta^17 v)_i - (v (i + 17) - v i))`,
    i.e., `(Delta^17 v)_i = v_{i + 17} - v_i (mod 17)`. -/
theorem mod17_delta17_congruence (v : Nat → Int) (i : Nat) :
    17 ∣ (delta17 v i - (v (i + 17) - v i)) := by
  have hmid :
      delta17 v i - (v (i + 17) - v i) =
      17 * (1 * v (i + 1) - 8 * v (i + 2) + 40 * v (i + 3) - 140 * v (i + 4)
            + 364 * v (i + 5) - 728 * v (i + 6) + 1144 * v (i + 7) - 1430 * v (i + 8)
            + 1430 * v (i + 9) - 1144 * v (i + 10) + 728 * v (i + 11) - 364 * v (i + 12)
            + 140 * v (i + 13) - 40 * v (i + 14) + 8 * v (i + 15) - 1 * v (i + 16)) := by
    simp only [delta17, intSum]
    have hc0 : delta17Coeff 0 = -1 := by decide
    have hc1 : delta17Coeff 1 = 17 := by decide
    have hc2 : delta17Coeff 2 = -136 := by decide
    have hc3 : delta17Coeff 3 = 680 := by decide
    have hc4 : delta17Coeff 4 = -2380 := by decide
    have hc5 : delta17Coeff 5 = 6188 := by decide
    have hc6 : delta17Coeff 6 = -12376 := by decide
    have hc7 : delta17Coeff 7 = 19448 := by decide
    have hc8 : delta17Coeff 8 = -24310 := by decide
    have hc9 : delta17Coeff 9 = 24310 := by decide
    have hc10 : delta17Coeff 10 = -19448 := by decide
    have hc11 : delta17Coeff 11 = 12376 := by decide
    have hc12 : delta17Coeff 12 = -6188 := by decide
    have hc13 : delta17Coeff 13 = 2380 := by decide
    have hc14 : delta17Coeff 14 = -680 := by decide
    have hc15 : delta17Coeff 15 = 136 := by decide
    have hc16 : delta17Coeff 16 = -17 := by decide
    have hc17 : delta17Coeff 17 = 1 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17]
    have h0 : i + 0 = i := Nat.add_zero i
    rw [h0]
    omega
  exact ⟨_, hmid⟩

/-- Mod-17 connected-component rank bound and 17-symmetry (Theorem 6.1):
    (a) From `rank_{F_17}(A mod 17) = r - c <= rank_Q(A) = t`, we obtain `r - t <= c`.
    (b) Whenever every mod-17 edge `{blk i, blk (i + 17)}` (`0 <= i < m`) joins vertices
        in the same connected component `comp (blk i) = comp (blk (i + 17))`, the union
        `U_a = {x : comp (blk x) = a}` is 17-symmetric (`i in U_a <-> i + 17 in U_a`),
        and its mod-17 signed edge difference vanishes identically. -/
theorem stage5_component_rank_and_symmetry
    (r c t m : Nat) (hcr : c ≤ r) (hrank : r - c ≤ t)
    (blk comp : Nat → Nat)
    (hedge : ∀ i, i < m → comp (blk i) = comp (blk (i + 17))) :
    r - t ≤ c ∧
    (∀ a i, i < m → (comp (blk i) = a ↔ comp (blk (i + 17)) = a)) ∧
    (∀ a i, i < m →
      (if comp (blk (i + 17)) == a then (1 : Int) else 0)
      - (if comp (blk i) == a then (1 : Int) else 0) = 0) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a i hi
    rw [hedge i hi]
  · intro a i hi
    rw [hedge i hi]
    omega

/-- Structurally recursive partition-shape existence check for Stage 5 (`D = 16`):
    does there exist `1 <= b_1 <= ... <= b_r` summing to `k` with `b_1 + ... + b_{t+1} >= k - 16`?
    Uses the exact non-decreasing prefix-average bound: for the remaining `m = t + 1 - idx`
    prefix slots out of `n = remCnt + 1` remaining slots, `n * (b_idx + ... + b_t) <= m * rem`. -/
def hasValidStage5ShapeAux (t need : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, rem, prefSum => rem == 0 && prefSum >= need
  | remCnt + 1, idx, lo, rem, prefSum =>
    if idx > t && prefSum < need then false
    else if idx <= t && prefSum < need && (remCnt + 1) * (need - prefSum) > (t + 1 - idx) * rem then false
    else
      let maxV := rem / (remCnt + 1)
      if lo > maxV then false
      else
        anyL (fun v =>
          let p' := if idx <= t then prefSum + v else prefSum
          hasValidStage5ShapeAux t need remCnt (idx + 1) v (rem - v) p')
          (rangeFrom lo (maxV - lo + 1))

def hasValidStage5Shape (k t r : Nat) : Bool :=
  hasValidStage5ShapeAux t (k - 16) r 0 1 k 0

/-- All violating `(t, r)` pairs with `(r - t - 1) / (r - 1) > gNum / gDen`
    admitting a valid Stage-5 shape at length `k`. -/
def violatingPairsForT (k t gNum gDen : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | r :: rs =>
    let rest := violatingPairsForT k t gNum gDen rs
    if (r - t - 1) * gDen > gNum * (r - 1) && hasValidStage5Shape k t r then
      (t, r) :: rest
    else rest

def violatingPairsLoop (k gNum gDen : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | t :: ts =>
    violatingPairsForT k t gNum gDen (rangeFrom (t + 2) (k + 1 - (t + 2)))
      ++ violatingPairsLoop k gNum gDen ts

def violatingPairs (k gNum gDen : Nat) : List (Nat × Nat) :=
  violatingPairsLoop k gNum gDen (rangeFrom 1 (k - 17))

/-- Exhaustive kernel verification of ALL 13 violating `(k, t, r)` pairs across
    `k in {21, 23, 25, 27, 29, 31}` (Corollary 6.2), explicitly confirming both
    `(1, 5)` and `(1, 6)` at `k = 23` and `c_min = r - t >= t + 2` on every triple. -/
theorem stage5_violating_pairs_complete :
    violatingPairs 21 4 5 = [(1, 7)] ∧
    violatingPairs 23 8 11 = [(1, 5), (1, 6)] ∧
    violatingPairs 25 2 3 = [(1, 5), (2, 8)] ∧
    violatingPairs 27 8 13 = [(1, 4), (2, 7), (3, 9)] ∧
    violatingPairs 29 4 7 = [(1, 4), (2, 6)] ∧
    violatingPairs 31 5 9 = [(1, 4), (2, 6), (3, 8)] ∧
    ([(1, 7), (1, 5), (1, 6), (1, 5), (2, 8), (1, 4), (2, 7), (3, 9),
      (1, 4), (2, 6), (1, 4), (2, 6), (3, 8)].all (fun (t, r) => r - t >= t + 2)) = true := by
  decide

/-! ## 5. Zero-Classical.choice Exact Rational atanh Master-Table Certification -/

/-- Positive rational number represented as an unreduced pair `(num, den)` (`den > 0`). -/
structure QPos where
  num : Nat
  den : Nat
  deriving Repr

/-- Exact least common multiple of the odd integers `1, 3, 5, ..., 25`, used as
    the common odd-divisor multiplier for the 12-term `atanh` series and its
    13th-term geometric tail (`2 * 12 + 1 = 25`), giving accuracy `< 1.2 * 10^{-12}`
    on `[1, 2)` (`z < 1/3`). -/
def oddLcm12 : Nat :=
  9 * 25 * 7 * 11 * 13 * 17 * 19 * 23

/-- Exact divisibility check: `oddLcm12` is divisible by every odd integer `2*m + 1`
    for `m = 0, 1, ..., 12`. -/
theorem oddLcm12_divisible :
    (List.range 13).all (fun m => oddLcm12 % (2 * m + 1) == 0) = true := by
  decide

/-- Forward-recursion numerator for the `N`-term `atanh` partial sum. -/
def atanhPartialNum (p q L : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    atanhPartialNum p q L m * (q * q) + (L / (2 * m + 1)) * (p ^ (2 * m + 1))

/-- Exact rational lower bound on `ln(a / b)` for `a > b > 0` via the 12-term
    monotone `atanh` series (`y = (a - b) / (a + b) = p / q`). -/
def lnAtanhLo12 (a b : Nat) : QPos :=
  let p := a - b
  let q := a + b
  { num := 2 * atanhPartialNum p q oddLcm12 12
    den := oddLcm12 * (q ^ 23) }

/-- Exact rational upper bound on `ln(a / b)` for `a > b > 0` via the 12-term
    `atanh` series plus its exact geometric tail `2 * y^25 / (25 * (1 - y^2))`. -/
def lnAtanhHi12 (a b : Nat) : QPos :=
  let p := a - b
  let q := a + b
  let loNum := 2 * atanhPartialNum p q oddLcm12 12
  let q2MinusP2 := q * q - p * p
  let tailNum := 2 * (oddLcm12 / 25) * (p ^ 25)
  { num := loNum * q2MinusP2 + tailNum
    den := oddLcm12 * (q ^ 23) * q2MinusP2 }

def qLt (x y : QPos) : Bool := x.num * y.den < y.num * x.den
def qLeProp (x y : QPos) : Prop := x.num * y.den ≤ y.num * x.den
def qLtProp (x y : QPos) : Prop := x.num * y.den < y.num * x.den
def qMul (x y : QPos) : QPos := { num := x.num * y.num, den := x.den * y.den }
def qDiv (x y : QPos) : QPos := { num := x.num * y.den, den := x.den * y.num }
def qAddNat (n : Nat) (x : QPos) : QPos := { num := n * x.den + x.num, den := x.den }

/-- Reduce a rational `a / b >= 1` into `[1, 2)` by exact powers of `2`:
    returns `(shift, a, b * 2^shift)` with `1 <= a / (b * 2^shift) < 2`. -/
def reducePow2 (a b : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, a, b)
  | fuel + 1 =>
    if a >= 2 * b then
      let (k, a', b') := reducePow2 a (2 * b) fuel
      (k + 1, a', b')
    else
      (0, a, b)

def ln2Lo : QPos := lnAtanhLo12 2 1
def ln2Hi : QPos := lnAtanhHi12 2 1

/-- Provable exact rational upper bound on `log_2(den / num) = log_2(1 / rho)`
    for `0 < num < den`. Exact integer output when `den / num` is a power of 2. -/
def log2InvHi (num den : Nat) : QPos :=
  let (k, a, b) := reducePow2 den num 16
  if a == b then
    { num := k, den := 1 }
  else
    qAddNat k (qDiv (lnAtanhHi12 a b) ln2Lo)

/-- Exact rational `m / 10^6` raised to power `n`. -/
def microPow (m n : Nat) : QPos :=
  { num := m ^ n, den := (1000000 : Nat) ^ n }

/-- Constructive cancellation `a * c < b * c -> a < b` over `Nat` (zero `Classical.choice`). -/
private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge =>
    False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)

/-- Constructive monotonicity of `qMul` on `QPos` (zero `Classical.choice`). -/
private theorem qMul_le_qMul {x1 y1 x2 y2 : QPos}
    (h1 : qLeProp x1 y1) (h2 : qLeProp x2 y2) :
    qLeProp (qMul x1 x2) (qMul y1 y2) := by
  unfold qLeProp qMul at *
  dsimp at *
  have hp := Nat.mul_le_mul h1 h2
  have hL : (x1.num * y1.den) * (x2.num * y2.den) = (x1.num * x2.num) * (y1.den * y2.den) := by
    rw [Nat.mul_assoc x1.num y1.den (x2.num * y2.den),
        Nat.mul_left_comm y1.den x2.num y2.den,
        ← Nat.mul_assoc x1.num x2.num (y1.den * y2.den)]
  have hR : (y1.num * x1.den) * (y2.num * x2.den) = (y1.num * y2.num) * (x1.den * x2.den) := by
    rw [Nat.mul_assoc y1.num x1.den (y2.num * x2.den),
        Nat.mul_left_comm x1.den y2.num x2.den,
        ← Nat.mul_assoc y1.num y2.num (x1.den * x2.den)]
  rw [hL, hR] at hp
  exact hp

/-- Constructive transitivity `x <= y -> y < z -> x < z` on `QPos` (zero `Classical.choice`). -/
private theorem qLt_of_qLe_of_qLt {x y z : QPos}
    (hx : 0 < x.den) (hxy : qLeProp x y) (hyz : qLtProp y z) :
    qLtProp x z := by
  unfold qLeProp qLtProp at *
  have h1 : x.num * z.den * y.den ≤ y.num * z.den * x.den := by
    have h := Nat.mul_le_mul_right z.den hxy
    rw [Nat.mul_right_comm x.num y.den z.den, Nat.mul_right_comm y.num x.den z.den] at h
    exact h
  have h2 : y.num * z.den * x.den < z.num * x.den * y.den := by
    have h := Nat.mul_lt_mul_of_pos_right hyz hx
    rw [Nat.mul_right_comm z.num y.den x.den] at h
    exact h
  exact nat_lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)

/-- Constructive Rankin composition monotone transfer for Tier 4 (`n = 4`, zero `Classical.choice`):
    if each true logarithm satisfies `l_j <= h_j` (`j = 1, 2, 3`) and
    `4^4 * 2^3 * gamma * h_1 * h_2 * h_3 < C_cert^4`, then the true Rankin bound
    satisfies `4^4 * 2^3 * gamma * l_1 * l_2 * l_3 < C_cert^4`. -/
theorem rankin_monotone_transfer_n4
    {coeff l1 h1 l2 h2 l3 h3 target : QPos}
    (hc : 0 < coeff.den) (hd1 : 0 < l1.den) (hd2 : 0 < l2.den) (hd3 : 0 < l3.den)
    (hle1 : qLeProp l1 h1) (hle2 : qLeProp l2 h2) (hle3 : qLeProp l3 h3)
    (hlt : qLtProp (qMul coeff (qMul h1 (qMul h2 h3))) target) :
    qLtProp (qMul coeff (qMul l1 (qMul l2 l3))) target := by
  have hcoeff : qLeProp coeff coeff := Nat.le_refl _
  have h23 := qMul_le_qMul hle2 hle3
  have h123 := qMul_le_qMul hle1 h23
  have hall := qMul_le_qMul hcoeff h123
  have hden : 0 < (qMul coeff (qMul l1 (qMul l2 l3))).den :=
    Nat.mul_pos hc (Nat.mul_pos hd1 (Nat.mul_pos hd2 hd3))
  exact qLt_of_qLe_of_qLt hden hall hlt

/-- Constructive Rankin composition monotone transfer for Tier 5 (`n = 5`, zero `Classical.choice`):
    if each true logarithm satisfies `l_j <= h_j` (`j = 1, 2, 3, 4`) and
    `5^5 * 2^4 * gamma * h_1 * h_2 * h_3 * h_4 < C_cert^5`, then the true Rankin bound
    satisfies `5^5 * 2^4 * gamma * l_1 * l_2 * l_3 * l_4 < C_cert^5`. -/
theorem rankin_monotone_transfer_n5
    {coeff l1 h1 l2 h2 l3 h3 l4 h4 target : QPos}
    (hc : 0 < coeff.den) (hd1 : 0 < l1.den) (hd2 : 0 < l2.den) (hd3 : 0 < l3.den) (hd4 : 0 < l4.den)
    (hle1 : qLeProp l1 h1) (hle2 : qLeProp l2 h2) (hle3 : qLeProp l3 h3) (hle4 : qLeProp l4 h4)
    (hlt : qLtProp (qMul coeff (qMul h1 (qMul h2 (qMul h3 h4)))) target) :
    qLtProp (qMul coeff (qMul l1 (qMul l2 (qMul l3 l4)))) target := by
  have hcoeff : qLeProp coeff coeff := Nat.le_refl _
  have h34 := qMul_le_qMul hle3 hle4
  have h234 := qMul_le_qMul hle2 h34
  have h1234 := qMul_le_qMul hle1 h234
  have hall := qMul_le_qMul hcoeff h1234
  have hden : 0 < (qMul coeff (qMul l1 (qMul l2 (qMul l3 l4)))).den :=
    Nat.mul_pos hc (Nat.mul_pos hd1 (Nat.mul_pos hd2 (Nat.mul_pos hd3 hd4)))
  exact qLt_of_qLe_of_qLt hden hall hlt

-- Precomputed distinct Stage-1..4 rational logarithm upper bounds for fast kernel checks.
def lg_4_5 : QPos := log2InvHi 4 5
def lg_5_6 : QPos := log2InvHi 5 6
def lg_17_20 : QPos := log2InvHi 17 20
def lg_6_7 : QPos := log2InvHi 6 7
def lg_7_8 : QPos := log2InvHi 7 8
def lg_8_9 : QPos := log2InvHi 8 9

def lg_247_700 : QPos := log2InvHi 247 700
def lg_2059_4800 : QPos := log2InvHi 2059 4800
def lg_18911_43200 : QPos := log2InvHi 18911 43200
def lg_347_770 : QPos := log2InvHi 347 770
def lg_18317_40320 : QPos := log2InvHi 18317 40320
def lg_884_1925 : QPos := log2InvHi 884 1925
def lg_448_975 : QPos := log2InvHi 448 975
def lg_97_210 : QPos := log2InvHi 97 210
def lg_157_330 : QPos := log2InvHi 157 330
def lg_257_540 : QPos := log2InvHi 257 540
def lg_1_2 : QPos := log2InvHi 1 2

def lg_34217_475200 : QPos := log2InvHi 34217 475200
def lg_4657_38000 : QPos := log2InvHi 4657 38000
def lg_1191_9500 : QPos := log2InvHi 1191 9500
def lg_27658_218625 : QPos := log2InvHi 27658 218625
def lg_444277_3498000 : QPos := log2InvHi 444277 3498000
def lg_131_1000 : QPos := log2InvHi 131 1000
def lg_101_750 : QPos := log2InvHi 101 750
def lg_821_6000 : QPos := log2InvHi 821 6000
def lg_209_1500 : QPos := log2InvHi 209 1500
def lg_25_144 : QPos := log2InvHi 25 144
def lg_1_5 : QPos := log2InvHi 1 5

def lg_1_256 : QPos := log2InvHi 1 256
def lg_4077_1024000 : QPos := log2InvHi 4077 1024000
def lg_8777_2048000 : QPos := log2InvHi 8777 2048000
def lg_4389_1024000 : QPos := log2InvHi 4389 1024000
def lg_1_81 : QPos := log2InvHi 1 81
def lg_9402601_759375000 : QPos := log2InvHi 9402601 759375000
def lg_601771_48600000 : QPos := log2InvHi 601771 48600000
def lg_3039721_243000000 : QPos := log2InvHi 3039721 243000000

def checkN4 (l1 l2 l4 : QPos) (gNum gDen cCert cPrior : Nat) : Bool :=
  let lhs := qMul { num := 2048 * gNum, den := gDen } (qMul l1 (qMul l2 l4))
  cCert < cPrior && qLt lhs (microPow cCert 4)

def checkN5 (l1 l2 l4 l8 : QPos) (gNum gDen cCert cPrior : Nat) : Bool :=
  let lhs := qMul { num := 50000 * gNum, den := gDen } (qMul l1 (qMul l2 (qMul l4 l8)))
  cCert < cPrior && qLt lhs (microPow cCert 5)

/-- Well-formedness of `ln(2)` enclosures and exact binary-power log values (`log_2(2) = 1`, `log_2(256) = 8`). -/
theorem enclosures_well_formed :
    ln2Lo.den > 0 ∧ ln2Hi.den > 0 ∧ qLt ln2Lo ln2Hi = true ∧
    lg_1_2.num = 1 ∧ lg_1_2.den = 1 ∧
    lg_1_256.num = 8 ∧ lg_1_256.den = 1 := by
  decide

/-- Certified Tier-4 new world records (`k = 12, 14, 15, 16`) and strict dominance
    over Donahue's 16 December 2026 records (`7.414505`, `6.110737`, `5.661571`, `5.469280`). -/
theorem certify_tier4_new_records :
    checkN4 lg_4_5   lg_247_700     lg_34217_475200 4 5 7406237 7414505 = true ∧ -- k = 12
    checkN4 lg_5_6   lg_2059_4800   lg_4657_38000   2 3 6036812 6110737 = true ∧ -- k = 14
    checkN4 lg_17_20 lg_18911_43200 lg_1191_9500    4 7 5594619 5661571 = true ∧ -- k = 15
    checkN4 lg_6_7   lg_18911_43200 lg_27658_218625 1 2 5334066 5469280 = true   -- k = 16
    := by
  decide

/-- Certified Tier-5 new world records for `k = 17..24` (8 lengths) and strict dominance
    over Donahue's 16 December 2026 records. -/
theorem certify_tier5_new_records_17_to_24 :
    checkN5 lg_6_7 lg_18911_43200 lg_444277_3498000 lg_1_256        1 1  12584409 12809294 = true ∧ -- k = 17
    checkN5 lg_6_7 lg_347_770     lg_131_1000       lg_1_256        1 1  12456994 12780491 = true ∧ -- k = 18
    checkN5 lg_6_7 lg_18317_40320 lg_101_750        lg_1_256        8 9  12109147 12450038 = true ∧ -- k = 19
    checkN5 lg_6_7 lg_884_1925    lg_821_6000       lg_1_256        8 9  12056545 12416064 = true ∧ -- k = 20
    checkN5 lg_6_7 lg_448_975     lg_209_1500       lg_1_256        4 5  11781818 12142960 = true ∧ -- k = 21
    checkN5 lg_7_8 lg_448_975     lg_209_1500       lg_1_256        4 5  11448271 12142403 = true ∧ -- k = 22
    checkN5 lg_7_8 lg_97_210      lg_209_1500       lg_4077_1024000 8 11 11209186 11904405 = true ∧ -- k = 23
    checkN5 lg_7_8 lg_157_330     lg_25_144         lg_8777_2048000 8 11 10832848 11506644 = true   -- k = 24
    := by
  decide

/-- Certified Tier-5 new world records for `k = 25..32` (8 lengths: `k = 27` and `k = 28`
    share `(8/9, 1/2, 1/5, 1/81, 8/13)` and `C_cert < 9.489872`) and strict dominance
    over Donahue's 16 December 2026 records (beating `10.419738` by `1.127589` at `k = 31`
    and pushing `C_32 < 9.098392 < 9.10`). -/
theorem certify_tier5_new_records_25_to_32 :
    checkN5 lg_7_8 lg_257_540 lg_25_144 lg_4389_1024000      2 3  10644904 11344053 = true ∧ -- k = 25
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_1_81              2 3   9643014 10419738 = true ∧ -- k = 26
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_1_81              8 13  9489872 10419738 = true ∧ -- k = 27
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_1_81              8 13  9489872 10419738 = true ∧ -- k = 28
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_9402601_759375000 4 7   9349003 10419738 = true ∧ -- k = 29
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_601771_48600000   4 7   9349000 10419738 = true ∧ -- k = 30
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_3039721_243000000 5 9   9292149 10419738 = true ∧ -- k = 31
    checkN5 lg_8_9 lg_1_2     lg_1_5    lg_3039721_243000000 1 2   9098392  9837145 = true ∧ -- k = 32
    10419738 - 9292149 = 1127589 := by
  decide

end HigherKLifts

#print axioms HigherKLifts.stage1_quad_expansion
#print axioms HigherKLifts.stage1_exact_affine_theta1
#print axioms HigherKLifts.stage1_symmetric_first_moment
#print axioms HigherKLifts.stage1_box_energy_bound
#print axioms HigherKLifts.twosided_dual_strict_bound
#print axioms HigherKLifts.monotone_mixed_exclusion_linearity
#print axioms HigherKLifts.operator_half_l1_norms_exact
#print axioms HigherKLifts.lifting_thresholds_and_moduli_exact
#print axioms HigherKLifts.stage4_m16_excludes_higher_m2
#print axioms HigherKLifts.howell_pivot_order_reduction
#print axioms HigherKLifts.stage4_howell_m16_certified
#print axioms HigherKLifts.stage4_howell_m27_k29_certified
#print axioms HigherKLifts.stage4_howell_m27_k30_k31_certified
#print axioms HigherKLifts.mod17_frobenius_binomials
#print axioms HigherKLifts.mod17_delta17_congruence
#print axioms HigherKLifts.stage5_component_rank_and_symmetry
#print axioms HigherKLifts.stage5_violating_pairs_complete
#print axioms HigherKLifts.oddLcm12_divisible
#print axioms HigherKLifts.enclosures_well_formed
#print axioms HigherKLifts.rankin_monotone_transfer_n4
#print axioms HigherKLifts.rankin_monotone_transfer_n5
#print axioms HigherKLifts.certify_tier4_new_records
#print axioms HigherKLifts.certify_tier5_new_records_17_to_24
#print axioms HigherKLifts.certify_tier5_new_records_25_to_32
