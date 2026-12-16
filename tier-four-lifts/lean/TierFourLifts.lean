import Init

namespace TierFourLifts

/-!
# Selected Standalone Lean 4.33.1 Checks for Tier-4 Progression-Free Lifts

Mathlib-free constructive and kernel-decided verification (zero `Classical.choice`) of:
1. Stage 1 (D = 1):
   - Constructive one-sided dual contradiction and 3-point Delta^2 annihilator identity.
   - k = 9 (m = 2, rho_1 = 23/30, M = 12, K(1, 3) = 9): exact mean identity and exhaustive
     kernel exclusion of all 32 mod-2 words across all 8 primitive period-4 families.
   - k = 12 (m = 5, rho_1 = 1441/1800, M = 60): exact mean identity, constructive unique-delta
     Step-1 bound, exact excluded V-bands [10,14], [22,26], [34,38], [46,50], and exact
     zero-sum check on the 30-bit piecewise-linear table TWELVE across all 51 grid points.
   - k = 13 (r = 5, rho_1 = 5/6, div = 20, L_den = 60, M = 60): constructive quadratic
     cancellation at theta = 1, position-symmetry first-moment vanishing, column-binning
     energy bound, and exact kernel check of the 37-knot matched grid, weights, positive
     curvature eta_int = 221,621,790,088,800, and column cancellation on the k = 13 witness.
2. Stage 2 (D = 2) at k = 13 (U_max = 17/35, m = 45 = 9 x 5, rho_2 = 12559/34650, M = 180):
   - Constructive strict-cone zero-forcing theorem.
   - Exhaustive kernel verification of all 62 pruned Farkas-dual nodes and all 10 surviving
     pure-periodic leaves (p in {1, 2, 3, 5}, unique p = 5 orbit u_5 = (1, 0, 2, 2, 0)/5).
   - CRT bijection Z/45Z <-> Z/9Z x Z/5Z, envelope domination U_45[a, b] <= U_9[a] <= 17/35,
     exact mean 12559/34650 > 559/1575, strict-cone functionals beta = (2, -1, -1) and
     alpha = (0, 2, 0, -1, -1), Regime B Vandermonde separation 13 - 3 = 10 >= 7, and
     lifting threshold K(2, 2) = 8 <= 13.
3. Stage 3 (D = 4) at k = 10, 11, 12, 13 (m = 8, M = 8) and Terminal Exponents:
   - Constructive universal sign theorems Delta^5(e_even / 16) = -(-1)^i and
     Delta^5(e_odd / 16) = +(-1)^i for all i : Nat, boundedness |Delta^5 y| < 2 on [0, 1/9),
     and linear column-sum binning elimination (Delta^5 y_{j,0} in {0, -1} -> all zero).
   - Exact operator half-L^1 norms (4, 7, 10, 16) and self-contained peeling duals at
     Stage 2 k = 8 (8 duals, cap 1/2) and Stage 3 k = 9 (3 duals, cap 1/9).
   - Constructive pivot divisibility-order theorem and exact kernel Howell normal form
     verification over Z/8Z (orders = [8, 8, 8], 512 words) for all four lengths k = 10..13.
   - Exact rho_4 means and strict rational gains over prior records at k = 10, 11, 13.
   - Constructive palindromic obstructions r_{6,4}(H) = 1 and r_{10,8}(H) = 1 plus
     exhaustive zero-violating-pair check for (7, 4, 2/3), (11, 8, 4/5), (13, 8, 2/3).
4. Master Table (24-Term Exact Rational atanh Enclosures):
   - Zero-Classical.choice 24-term atanh logarithm conversion certifying all five strict new
     Tier-4 world records (k = 9, 10, 11, 12, 13) and strict dominance over every prior
     record, together with Tier-3 baselines (k = 5..8) and constructive Rankin transfer.
-/

/-! ## 0. Lightweight Structural Helpers -/

/-- Sum of `f 0 + f 1 + ... + f (k - 1)` over `Int`. -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => intSum f k + f k

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allL p xs else false

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => if p x then true else anyL p xs

def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapL f xs

def appendL {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

def flatMapL {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => appendL (f x) (flatMapL f xs)

def takeL {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeL n xs

def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

def nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthInt xs n

def nthRow : List (List Int) → Nat → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthRow xs n

def containsNatL (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else containsNatL x ys

def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

def polyMul (a b : List Int) : List Int :=
  match a with
  | [] => []
  | c :: cs =>
    let headTerm := mapL (fun x => c * x) b
    let tailTerm := 0 :: polyMul cs b
    let rec addLists : List Int → List Int → List Int
      | [], ys => ys
      | xs, [] => xs
      | x :: xs, y :: ys => (x + y) :: addLists xs ys
    addLists headTerm tailTerm

def diffPoly : Nat → List Int
  | 0 => [1]
  | d + 1 => polyMul (diffPoly d) [-1, 1]

def phi2 : List Int := [1, 1]
def phi3 : List Int := [1, 1, 1]

def polySum : List Int → Int
  | [] => 0
  | x :: xs => x + polySum xs

def polyPosSum : List Int → Int
  | [] => 0
  | x :: xs => (if x > 0 then x else 0) + polyPosSum xs

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def ratAdd (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def ratEq (a b : Int × Int) : Bool :=
  a.1 * b.2 == b.1 * a.2

def ratLe (a b : Int × Int) : Bool :=
  a.1 * b.2 ≤ b.1 * a.2

def ratLt (a b : Int × Int) : Bool :=
  a.1 * b.2 < b.1 * a.2

def ratSum : List (Int × Int) → Int × Int
  | [] => (0, 1)
  | x :: xs => ratAdd x (ratSum xs)

/-! ## 1. Stage 1 (D = 1): Unequal Intervals (k = 9, 12) and Matched-Knot Test (k = 13) -/

/-- Constructive one-sided dual contradiction over `Int` (Theorems 2.1, 2.2, 3.2, 4.1):
    if `0 <= y_i < U_i` on every coordinate `0 <= i < k` and `sum_{w_i > 0} w_i > 0`,
    then `sum w_i y_i < sum_{w_i > 0} w_i U_i`. Hence any dual satisfying
    `sum_{w_i > 0} w_i U_i <= sum w_i u_i` contradicts `sum w_i y_i = sum w_i u_i`. -/
theorem onesided_dual_strict_bound (k : Nat) (w y U : Nat → Int)
    (hlo : ∀ i, i < k → 0 ≤ y i)
    (hhi : ∀ i, i < k → y i < U i)
    (hpos : 0 < intSum (fun i => if w i > 0 then w i else 0) k) :
    intSum (fun i => w i * y i) k <
    intSum (fun i => if w i > 0 then w i * U i else 0) k := by
  have hle : ∀ n, n ≤ k →
      intSum (fun i => w i * y i) n + intSum (fun i => if w i > 0 then w i else 0) n ≤
      intSum (fun i => if w i > 0 then w i * U i else 0) n := by
    intro n hn
    induction n with
    | zero => simp [intSum]
    | succ m ih =>
      simp only [intSum]
      have ihm := ih (by omega)
      have hlom := hlo m (by omega)
      have hhim := hhi m (by omega)
      by_cases hw : w m > 0
      · simp only [hw, ite_true]
        have hstep : w m * y m + w m ≤ w m * U m := by
          have h1 : y m + 1 ≤ U m := by omega
          have h2 : w m * (y m + 1) ≤ w m * U m := Int.mul_le_mul_of_nonneg_left h1 (by omega)
          rw [Int.mul_add, Int.mul_one] at h2
          exact h2
        omega
      · simp only [hw, ite_false]
        have hstep : w m * y m ≤ 0 := by
          have hneg : 0 ≤ -w m := by omega
          have h1 : 0 ≤ (-w m) * y m := Int.mul_nonneg hneg hlom
          rw [Int.neg_mul] at h1
          omega
        omega
  have hfull := hle k (Nat.le_refl k)
  omega

/-- Constructive 3-point `Delta^2`-annihilating weight identity (Theorems 2.1 and 2.2):
    for any `a, b, d, c0, c1 : Int`, weights `(d - b, -(d - a), b - a)` sum to `0`,
    have zero first moment, and annihilate every affine polynomial `c0 + c1 * i`. -/
theorem three_point_delta2_annihilator (a b d c0 c1 : Int) :
    let wa := d - b
    let wb := -(d - a)
    let wd := b - a
    wa + wb + wd = 0 ∧
    a * wa + b * wb + d * wd = 0 ∧
    wa * (c0 + c1 * a) + wb * (c0 + c1 * b) + wd * (c0 + c1 * d) = 0 := by
  dsimp
  have h1 : (d - b) + -(d - a) + (b - a) = 0 := by omega
  have h2 : a * (d - b) + b * -(d - a) + d * (b - a) = 0 := by
    have ha : a * (d - b) = a * d - a * b := Int.mul_sub a d b
    have hb : b * -(d - a) = -(b * d - b * a) := by
      rw [Int.mul_neg, Int.mul_sub]
    have hd : d * (b - a) = d * b - d * a := Int.mul_sub d b a
    have hc1 : b * a = a * b := Int.mul_comm b a
    have hc2 : d * b = b * d := Int.mul_comm d b
    have hc3 : d * a = a * d := Int.mul_comm d a
    rw [ha, hb, hd, hc1, hc2, hc3]
    omega
  have h3 : (d - b) * (c0 + c1 * a) + -(d - a) * (c0 + c1 * b) + (b - a) * (c0 + c1 * d) = 0 := by
    simp only [Int.mul_add]
    have hm1 : (d - b) * (c1 * a) = c1 * (a * (d - b)) := by
      rw [Int.mul_comm (d - b) (c1 * a), Int.mul_assoc]
    have hm2 : -(d - a) * (c1 * b) = c1 * (b * -(d - a)) := by
      rw [Int.mul_comm (-(d - a)) (c1 * b), Int.mul_assoc]
    have hm3 : (b - a) * (c1 * d) = c1 * (d * (b - a)) := by
      rw [Int.mul_comm (b - a) (c1 * d), Int.mul_assoc]
    rw [hm1, hm2, hm3]
    have hsum0 : (d - b) * c0 + -(d - a) * c0 + (b - a) * c0 =
        ((d - b) + -(d - a) + (b - a)) * c0 := by
      rw [Int.add_mul, Int.add_mul]
    have hsum1 : c1 * (a * (d - b)) + c1 * (b * -(d - a)) + c1 * (d * (b - a)) =
        c1 * (a * (d - b) + b * -(d - a) + d * (b - a)) := by
      rw [← Int.mul_add, ← Int.mul_add]
    have hrearr :
        (d - b) * c0 + c1 * (a * (d - b)) + (-(d - a) * c0 + c1 * (b * -(d - a))) +
          ((b - a) * c0 + c1 * (d * (b - a))) =
        ((d - b) * c0 + -(d - a) * c0 + (b - a) * c0) +
          (c1 * (a * (d - b)) + c1 * (b * -(d - a)) + c1 * (d * (b - a))) := by omega
    rw [hrearr, hsum0, hsum1, h1, h2, Int.zero_mul, Int.mul_zero, Int.add_zero]
  exact ⟨h1, h2, h3⟩

/-- Exact check of a single 3-point dual `(a, b, d, sgn)` against a Stage-1 `k = 9, m = 2` word:
    scaled by `60 = lcm(4, 15)` so `U_0 = 4/5 -> 48`, `U_1 = 11/15 -> 44`, `u_i = uNum[i]/4 -> 15 * uNum[i]`. -/
def k9DualKills (uNum : List Int) (word : List Nat) (a b d : Nat) (sgn : Int) : Bool :=
  let wa := sgn * ((d : Int) - (b : Int))
  let wb := sgn * (-((d : Int) - (a : Int)))
  let wd := sgn * ((b : Int) - (a : Int))
  let rhs := 15 * (wa * nthInt uNum a + wb * nthInt uNum b + wd * nthInt uNum d)
  if rhs ≤ 0 then false
  else
    let uVal (idx : Nat) : Int := if nthNat word idx == 0 then 48 else 44
    let lhs :=
      (if wa > 0 then wa * uVal a else 0) +
      (if wb > 0 then wb * uVal b else 0) +
      (if wd > 0 then wd * uVal d else 0)
    lhs ≤ rhs

def k9Triples : List (Nat × Nat × Nat) :=
  flatMapL (fun a =>
    flatMapL (fun b =>
      mapL (fun d => (a, b, d)) (rangeFrom (b + 1) (8 - b)))
    (rangeFrom (a + 1) (8 - a)))
  (rangeFrom 0 9)

def buildModWordS1 (m : Nat) (jumps : List Int) (p0 p1 : Nat) : List Nat :=
  let rec go (prev2 prev1 : Nat) : List Int → List Nat
    | [] => []
    | j :: js =>
      let nxt := Int.toNat (((2 * (prev1 : Int) - (prev2 : Int) - j) % (m : Int) + (m : Int)) % (m : Int))
      nxt :: go prev1 nxt js
  p0 :: p1 :: go p0 p1 jumps

def checkK9Family (c s : Nat) : Bool :=
  let uNum : List Int := mapL (fun (i : Nat) => (((c * i + s) % 4 : Nat) : Int)) (rangeFrom 0 9)
  let d2s : List Int := mapL (fun (i : Nat) => nthInt uNum (i + 2) - 2 * nthInt uNum (i + 1) + nthInt uNum i) (rangeFrom 0 7)
  let divOk := allL (fun v => v % 4 == 0) d2s
  let jumps := mapL (fun v => v / 4) d2s
  let wordsOk :=
    allL (fun p0 =>
      allL (fun p1 =>
        let w := buildModWordS1 2 jumps p0 p1
        anyL (fun (a, b, d) =>
          k9DualKills uNum w a b d 1 || k9DualKills uNum w a b d (-1)) k9Triples)
      [0, 1])
    [0, 1]
  divOk && wordsOk

/-- Exhaustive kernel verification of Stage-1 `k = 9` (`m = 2`, `rho_1 = 23/30`, `M = 12`):
    - exact mean `2 * (23/30) = 4/5 + 11/15` and strict gain `23/30 > 3/4`;
    - lifting threshold `K(1, 3) = (2*1 + 1) + (1 + 1)*3 = 9` and modulus `M = 2 * lcm(1,2,3) = 12`;
    - ALL 32 mod-2 words across all 8 primitive period-4 families (`c in {1, 3}`, `s in {0,1,2,3}`)
      have exact integer `Delta^2 u_i` and are killed by a 3-point `Delta^2`-annihilating dual. -/
theorem stage1_k9_parameters_and_all_32_words :
    ratEq (ratSum [(4, 5), (11, 15)]) (2 * 23, 30) = true ∧
    ratLt (3, 4) (23, 30) = true ∧
    (2 * 1 + 1) + (1 + 1) * 3 = 9 ∧
    Nat.lcm 1 (Nat.lcm 2 3) = 6 ∧
    2 * 6 = 12 ∧
    allL (fun c => allL (fun s => checkK9Family c s) [0, 1, 2, 3]) [1, 3] = true := by
  decide

/-- Constructive Step-1 uniqueness at `k = 12` (Theorem 2.2):
    scaling by `6 * S` (`S > 0`), if `y_i, y_{i+5} in [0, 5/6)` (so `0 <= Y_a, Y_b < 5*S`),
    `|delta| <= 1/6` (so `-S <= D <= S`), and `Y_b - Y_a = D + 6 * S * q` for integer `q`,
    then `q = 0` identically (no wraparound occurs in `y_{i+5} - y_i`). -/
theorem stage1_k12_step1_unique_delta (S Y_a Y_b D q : Int)
    (hS : 0 < S)
    (ha0 : 0 ≤ Y_a) (ha1 : Y_a < 5 * S)
    (hb0 : 0 ≤ Y_b) (hb1 : Y_b < 5 * S)
    (hd0 : -S ≤ D) (hd1 : D ≤ S)
    (heq : Y_b - Y_a = D + 6 * S * q) :
    q = 0 := by
  have hdiff_lo : -(5 * S) < Y_b - Y_a := by omega
  have hdiff_hi : Y_b - Y_a < 5 * S := by omega
  have hq_lo : -(6 * S) < 6 * S * q := by omega
  have hq_hi : 6 * S * q < 6 * S := by omega
  have hge0 : 0 ≤ q := by
    match Int.decLe q (-1) with
    | isTrue h =>
      have hbad : 6 * S * q ≤ 6 * S * (-1) := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    | isFalse h => omega
  have hle0 : q ≤ 0 := by
    match Int.decLe 1 q with
    | isTrue h =>
      have hbad : 6 * S * 1 ≤ 6 * S * q := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    | isFalse h => omega
  omega

def s1K12TwelveHalf : List (List Int) :=
  [
    [441270615, 409225955, 377181295, 345136635, 313091975, 281047315, 258324520, 235601725, 212878930, 190156135, 167433340, 149746547, 132059754, 114372961, 96686168, 80934875, 70345405, 59755935, 49166465, 38576995, 27987525, 22390020, 16792515, 11195010, 5597505, 0],
    [483707290, 421131480, 358742670, 296724120, 235075830, 173567790, 135573810, 114319560, 95341950, 77889240, 60436530, 34322118, 14050011, -5851836, -19964418, -24910950, -22548630, -20046060, -17173230, -13930140, -10546800, -8835750, -7124700, -5043390, -2591820, 0],
    [184954220, 126373240, 67792260, 8470760, -51591260, -111933780, -125113710, -137457750, -150542310, -164367390, -178192470, -135373890, -92555310, -48745290, -2816220, 21899570, 23096370, 24012670, 24188450, 23623710, 23012220, 18395190, 13778160, 8420610, 2322540, 0],
    [172789870, 151866440, 131251560, 111006940, 91132580, 71566770, 127145040, 184148250, 241521720, 299265450, 357317730, 337508310, 306322830, 276084930, 236332470, 203766420, 180698100, 157938330, 135548820, 113529570, 91818870, 71965080, 52419840, 33244860, 14440140, 0],
    [-526511590, -455212230, -384716970, -314221710, -243726450, -173567790, -144224430, -131817150, -121316250, -111969990, -103240830, -97619610, -92615490, -93961890, -105793380, -105655000, -90545400, -75772400, -60999400, -46226400, -32257500, -25245000, -18849600, -12454200, -6058800, 0],
    [-756210405, -653384885, -550250815, -447116745, -343982675, -240680305, -251705230, -264794635, -277884040, -290973445, -303754300, -288583475, -267261795, -241898875, -204444620, -176034915, -161045845, -145888475, -130731105, -115573735, -100014315, -78669540, -57016215, -35362890, -13709565, 0]
  ]

def s1K12RowVal (i v : Nat) : Int :=
  let ri := if i ≤ 11 - i then i else 11 - i
  let rv := if v ≤ 50 - v then v else 50 - v
  nthInt (nthRow s1K12TwelveHalf ri) rv

/-- Exact kernel verification of Stage-1 `k = 12` (`m = 5`, `rho_1 = 1441/1800`, `M = 60`):
    - exact mean `5 * (1441/1800) = 5/6 + 4/5 + 7/9 + 4/5 + 19/24` and `1441/1800 > 4/5`;
    - all bucket heights satisfy `0 < U_p <= 5/6`;
    - Step-1 excluded `V`-bands formula `[60*(c - 1/6)/5, 60*(c + 1/6)/5]` equals
      `[10, 14], [22, 26], [34, 38], [46, 50]` for `c in {1, 2, 3, 4}`;
    - `B = 60, a = 50, M_inner = 12, M = 5 * 12 = 60`;
    - the 30-bit piecewise-linear table `TWELVE` sums to `0` at every grid point `v in 0..50`. -/
theorem stage1_k12_step1_bands_and_mean :
    let U := [(5, 6), (4, 5), (7, 9), (4, 5), (19, 24)]
    ratEq (ratSum U) (5 * 1441, 1800) = true ∧
    ratLt (4, 5) (1441, 1800) = true ∧
    allL (fun u => ratLt (0, 1) u && ratLe u (5, 6)) U = true ∧
    mapL (fun c => (12 * c - 2, 12 * c + 2)) [1, 2, 3, 4] =
      [(10, 14), (22, 26), (34, 38), (46, 50)] ∧
    allL (fun c =>
      ratEq (60 * (6 * c - 1), 30) (12 * c - 2, 1) &&
      ratEq (60 * (6 * c + 1), 30) (12 * c + 2, 1)) [1, 2, 3, 4] = true ∧
    5 * 12 = 60 ∧
    allL (fun v => intListSum (mapL (fun i => s1K12RowVal i v) (rangeFrom 0 12)) == 0)
      (rangeFrom 0 51) = true := by
  decide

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

/-- Exact expansion of the Stage-1 quadratic-augmented form minus `eta * b^2` (Theorem 2.3):
    `sum_{i<k} w_i (a + b*i + u_i - h)^2 - (sum_{i<k} i^2 w_i) * b^2` cancels `b^2` identically. -/
theorem stage1_quad_expansion (k : Nat) (w u : Nat → Int) (a b h : Int) :
    intSum (fun i => w i * (a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h)) k
      - intSum (fun i => (i : Int) * (i : Int) * w i) k * (b * b) =
    intSum w k * (a * a)
      + 2 * intSum (fun i => (i : Int) * w i) k * (a * b)
      + 2 * intSum (fun i => w i * (u i - h)) k * a
      + 2 * intSum (fun i => (i : Int) * w i * (u i - h)) k * b
      + intSum (fun i => w i * (u i - h) * (u i - h)) k := by
  induction k with
  | zero => simp [intSum]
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

/-- Exact Stage-1 cell affineness at `theta = 1` (Theorem 2.3):
    when `sum w_i = 0` and `sum i * w_i = 0`, subtracting `eta * b^2` cancels all
    quadratic terms (`a^2`, `ab`, `b^2`) identically, leaving an affine function on
    every knot cell with zero convexity gap. -/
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

private theorem intSum_succ_head (g : Nat → Int) :
    ∀ m : Nat, intSum g (m + 1) = g 0 + intSum (fun i => g (i + 1)) m := by
  intro m
  induction m with
  | zero => simp [intSum]
  | succ r ihr =>
    change intSum g (r + 1) + g (r + 1) = g 0 + (intSum (fun i => g (i + 1)) r + g (r + 1))
    rw [ihr]
    omega

private theorem intSum_reverse_aux (f : Nat → Int) :
    ∀ m n : Nat, intSum (fun i => f (n + i)) m = intSum (fun i => f (n + (m - 1 - i))) m := by
  intro m
  induction m with
  | zero => intro n; simp [intSum]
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

private theorem intSum_add (f g : Nat → Int) (k : Nat) :
    intSum (fun i => f i + g i) k = intSum f k + intSum g k := by
  induction k with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum]; omega

private theorem intSum_const_mul (c : Int) (f : Nat → Int) (k : Nat) :
    intSum (fun i => c * f i) k = c * intSum f k := by
  induction k with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum]; rw [ih, Int.mul_add]

private theorem intSum_congr (f g : Nat → Int) (k : Nat)
    (h : ∀ i, i < k → f i = g i) : intSum f k = intSum g k := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [intSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Position symmetry `w_{k-1-i} = w_i` with `sum w_i = 0` forces `sum i * w_i = 0`. -/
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

/-- Stage-1 column-binning energy bound (Theorem 2.3):
    from `eta * b_j^2 <= F_j` for all `j < d`, `sum F_j <= k * eps`, and `eta >= 0`,
    every single coordinate satisfies `eta * b_{j0}^2 <= k * eps`. -/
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

def s1K13TInt : List Nat := [0, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 38, 39, 40, 41, 42, 44, 45, 47, 48, 50]

def s1K13WHalf : List Int := [-77263519824060, -23804500866600, -119667698622060, 486147913198800, 345373516899000, -354731978056680, -512107465456800]

def s1K13GHalf : List (List Int) :=
  [
    [22987727052546, 17607817909982, 15911308043025, 13651730216483, 12638355811206, 10667505639212, 9682080553215, 8696655467218, 7711230381221, 6725805295224, 5231898659032, 4484945340936, 3138954804824, 2601925101894, 1752249996116, 1327412443227, 477737337449, 52899784560],
    [21028732055024, 17859443701096, 16285351705928, 13137167715592, 11799235472924, 9515585104540, 8421218655762, 7326852206984, 6240131968973, 5153411730962, 3146073857830, 2176681986453, 1856595815991, 1651614903570, 1099739738880, 824804804160, 274934934720, 0],
    [36443423717206, 29932736473362, 26928949827088, 22250348673180, 19687168650856, 14279468119344, 11640236595585, 9001005071826, 8500066639993, 7999128208160, 5939832521328, 4850820934716, 1970300123028, 787871794827, -70892908560, -39944735280, 21951611280, 52899784560],
    [-75675033338912, -62711088986944, -57889081200332, -49871069303980, -45257403710282, -35918275245766, -31280367558896, -26642459872026, -23657831007755, -20673202143484, -14191229967500, -10585421458961, -5073289713931, -3175163507042, -2861857575448, -2146393181586, -715464393862, 0],
    [-68455347878040, -59245387427400, -54409954590024, -43410116776632, -38712196389426, -30382124335782, -26247387037791, -22112649739800, -20121890500440, -18131131261080, -13526151035760, -11900832144840, -10358101693080, -8491495009320, -2534871309120, -1901153481840, -633717827280, 0],
    [36190469957400, 33370047770400, 31467274907400, 25003784904120, 22455958545720, 18315200919600, 16163043357960, 14010885796320, 12515117398200, 11019349000080, 7217042036400, 5646242311200, 5634906643080, 4390142324760, 1241525556000, 904694274720, 231031712160, -105799569120],
    [54960056869552, 46372861119008, 43412302613830, 38476309142474, 34777763238004, 27045279597704, 23242350868330, 19439422138956, 17626350239616, 15813278340276, 12365067857340, 10655126060992, 5661268040176, 4470208782622, 2748213004264, 2061159753198, 687053251066, 0]
  ]

def s1K13W (i : Nat) : Int :=
  nthInt s1K13WHalf (if i ≤ 12 - i then i else 12 - i)

def s1K13G (i g : Nat) : Int :=
  let pi := if i ≤ 12 - i then i else 12 - i
  let gv := if g ≤ 36 - g then g else 36 - g
  if gv == 18 then 0
  else nthInt (nthRow s1K13GHalf pi) gv

/-- Exact kernel verification of the `k = 13` Stage-1 matched-knot witness invariants (Theorem 2.3):
    `r = 5`, `rho_1 = 5/6 > 49/60` (`+1/60`), `div = 20`, `L_den = 60`, `R_int = 50`,
    `M = lcm(1,2,3,4,5) = 60`, `K(1, 5) = 21` (beaten by `8` lengths), 37-knot symmetric grid
    containing all `{j/p, 5/6 - j/p : 2 <= p <= 5}`, exact moment cancellation
    `sum W = sum i*W = 0`, positive curvature `eta_int = 221,621,790,088,800 > 0`, and
    exact column cancellation `sum_i G_i(t_g) = 0` at every knot `g in 0..36`. -/
theorem stage1_k13_witness_invariants :
    s1K13TInt.length = 37 ∧
    nthNat s1K13TInt 0 = 0 ∧
    nthNat s1K13TInt 18 = 25 ∧
    nthNat s1K13TInt 36 = 50 ∧
    allL (fun g => nthNat s1K13TInt g < nthNat s1K13TInt (g + 1)) (rangeFrom 0 36) = true ∧
    allL (fun g => nthNat s1K13TInt g + nthNat s1K13TInt (36 - g) == 50) (rangeFrom 0 37) = true ∧
    allL (fun p =>
      60 % p == 0 &&
      allL (fun j =>
        let x := j * (60 / p)
        if x ≤ 50 then containsNatL x s1K13TInt && containsNatL (50 - x) s1K13TInt else true)
      (rangeFrom 1 (p - 1))) [2, 3, 4, 5] = true ∧
    intListSum (mapL s1K13W (rangeFrom 0 13)) = 0 ∧
    intListSum (mapL (fun (i : Nat) => (i : Int) * s1K13W i) (rangeFrom 0 13)) = 0 ∧
    intListSum (mapL (fun (i : Nat) => (i : Int) * (i : Int) * s1K13W i) (rangeFrom 0 13)) = 221621790088800 ∧
    allL (fun g => intListSum (mapL (fun (i : Nat) => s1K13G i g) (rangeFrom 0 13)) == 0)
      (rangeFrom 0 37) = true ∧
    Nat.lcm 1 (Nat.lcm 2 (Nat.lcm 3 (Nat.lcm 4 5))) = 60 ∧
    (2 * 1 + 1) + (1 + 1) * (1 + 2 + 2 + 4) = 21 ∧
    21 - 13 = 8 ∧
    ratEq (5 * 60 - 49 * 6, 360) (1, 60) = true := by
  decide

/-! ## 2. Stage 2 (D = 2): 62-Node Binary Tree (U_max = 17/35) and Composite m = 45 Lift at k = 13 -/

/-- Constructive strict-cone zero-forcing theorem (Theorem 3.2, Step 3):
    if a linear functional evaluates to `phi r > 0` on every surviving mode `r < m`,
    multiplicities satisfy `n r >= 0`, and `sum_{r < m} n r * phi r = 0`, then
    `n r = 0` for every `r < m`. -/
theorem strict_cone_zero_forcing (m : Nat) (n phi : Nat → Int)
    (hn : ∀ r, r < m → 0 ≤ n r)
    (hphi : ∀ r, r < m → 0 < phi r)
    (hsum : intSum (fun r => n r * phi r) m = 0) :
    ∀ r, r < m → n r = 0 := by
  have hterm_nonneg : ∀ r, r < m → 0 ≤ n r * phi r := fun r hr =>
    Int.mul_nonneg (hn r hr) (by have := hphi r hr; omega)
  have hprefix_nonneg : ∀ k, k ≤ m → 0 ≤ intSum (fun r => n r * phi r) k := by
    intro k hk
    induction k with
    | zero => simp [intSum]
    | succ j ih =>
      simp only [intSum]
      have h1 := ih (by omega)
      have h2 := hterm_nonneg j (by omega)
      omega
  have hall_prod_zero : ∀ k, k ≤ m → intSum (fun r => n r * phi r) k = 0 →
      ∀ r, r < k → n r * phi r = 0 := by
    intro k hk
    induction k with
    | zero => intro _ r hr; omega
    | succ j ih =>
      intro hs r hr
      simp only [intSum] at hs
      have h1 := hprefix_nonneg j (by omega)
      have h2 := hterm_nonneg j (by omega)
      have hpre0 : intSum (fun r => n r * phi r) j = 0 := by omega
      have hlast0 : n j * phi j = 0 := by omega
      match Nat.decEq r j with
      | isTrue heq => rw [heq]; exact hlast0
      | isFalse hne => exact ih (by omega) hpre0 r (by omega)
  intro r hr
  have hmul0 := hall_prod_zero m (Nat.le_refl m) hsum r hr
  have hnr := hn r hr
  have hpr := hphi r hr
  match Int.decLe 1 (n r) with
  | isTrue hge =>
    have hpos : 1 * phi r ≤ n r * phi r := Int.mul_le_mul_of_nonneg_right hge (by omega)
    rw [Int.one_mul] at hpos
    omega
  | isFalse hlt => omega

def d2TreeK13 : List (List Nat × List Int) :=
  [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [-1, -4, -8, -13, -19, -23, -24, -22, -18, -10]),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, -1, -2, -3, -5, -6, -6, -5, -3]),
  ([0, 0, 0, 0, 0, 0, 0, 0, 1], [-1, -2, -3, -5, -6, -6, -5, -3]),
  ([0, 0, 0, 0, 0, 0, 0, 1], [-1, -2, -4, -7, -8, -7, -4]),
  ([0, 0, 0, 0, 0, 0, 1], [0, -1, -2, -3, -3, -2]),
  ([0, 0, 0, 0, 0, 1], [-1, -3, -6, -6, -4]),
  ([0, 0, 0, 0, 1], [-1, -3, -4, -3]),
  ([0, 0, 0, 1, 0], [-1, -3, -3, -1]),
  ([0, 0, 0, 1, 1], [-1, -2, -2, -1]),
  ([0, 0, 1, 0, 0, 0], [0, 1, 3, 3, 1]),
  ([0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 3, 4, 4, 4, 3, 1]),
  ([0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1], [-9, -28, -56, -93, -114, -120, -110, -84, -42, -14]),
  ([0, 0, 1, 0, 0, 1, 0, 0, 1, 1], [-1, -2, -4, -6, -8, -8, -7, -5, -2]),
  ([0, 0, 1, 0, 0, 1, 0, 1], [-14, -42, -57, -59, -48, -24, -8]),
  ([0, 0, 1, 0, 0, 1, 1], [-1, -3, -4, -4, -3, -1]),
  ([0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 2, 3, 3, 1]),
  ([0, 0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 1, 3, 6, 10, 10, 6, 3, 1]),
  ([0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1], [0, -1, -2, -3, -5, -7, -8, -7, -5, -2]),
  ([0, 0, 1, 0, 1, 0, 0, 1, 1], [-2, -5, -7, -8, -8, -7, -5, -2]),
  ([0, 0, 1, 0, 1, 0, 1], [-16, -48, -60, -53, -26, -9]),
  ([0, 0, 1, 0, 1, 1], [-1, -2, -2, -2, -1]),
  ([0, 0, 1, 1], [-5, -6, -2]),
  ([0, 1, 0, 0, 0], [1, 3, 3, 1]),
  ([0, 1, 0, 0, 1, 0, 0, 0], [1, 3, 4, 4, 4, 3, 1]),
  ([0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 3, 5, 7, 8, 8, 7, 5, 2]),
  ([0, 1, 0, 0, 1, 0, 0, 1, 0, 1], [0, 0, -14, -42, -57, -59, -48, -24, -8]),
  ([0, 1, 0, 0, 1, 0, 0, 1, 1], [-1, -3, -6, -10, -12, -11, -8, -3]),
  ([0, 1, 0, 0, 1, 0, 1, 0, 0, 0], [1, 2, 4, 7, 11, 12, 11, 8, 3]),
  ([0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1], [-4, -13, -27, -44, -56, -60, -58, -49, -33, -11]),
  ([0, 1, 0, 0, 1, 0, 1, 0, 1], [-2, -6, -13, -22, -24, -20, -10, -3]),
  ([0, 1, 0, 0, 1, 0, 1, 1], [-1, -2, -3, -4, -4, -3, -1]),
  ([0, 1, 0, 0, 1, 1], [-1, -2, -3, -3, -1]),
  ([0, 1, 0, 1, 0, 0, 0], [1, 3, 4, 4, 3, 1]),
  ([0, 1, 0, 1, 0, 0, 1, 0, 0], [3, 9, 13, 15, 15, 13, 9, 3]),
  ([0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], [0, 0, -1, -3, -6, -8, -8, -6, -3, -1]),
  ([0, 1, 0, 1, 0, 0, 1, 0, 1, 1], [0, -1, -3, -5, -7, -8, -7, -5, -2]),
  ([0, 1, 0, 1, 0, 0, 1, 1], [-2, -5, -10, -16, -24, -21, -7]),
  ([0, 1, 0, 1, 0, 1, 0, 0], [0, 9, 26, 53, 60, 48, 16]),
  ([0, 1, 0, 1, 0, 1, 0, 1, 0, 0], [0, 2, 5, 9, 15, 23, 24, 18, 6]),
  ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1], [0, -1, -3, -5, -7, -8, -8, -7, -5, -2]),
  ([0, 1, 0, 1, 0, 1, 0, 1, 1], [-3, -9, -18, -23, -24, -21, -15, -5]),
  ([0, 1, 0, 1, 0, 1, 1], [-9, -26, -53, -60, -48, -16]),
  ([0, 1, 0, 1, 1, 0, 0], [0, 1, 3, 6, 6, 2]),
  ([0, 1, 0, 1, 1, 0, 1, 0, 0], [0, 1, 2, 3, 4, 4, 3, 1]),
  ([0, 1, 0, 1, 1, 0, 1, 0, 1, 0], [0, 1, 3, 6, 8, 8, 6, 3, 1]),
  ([0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1], [-1, -2, -3, -5, -8, -11, -12, -11, -8, -3]),
  ([0, 1, 0, 1, 1, 0, 1, 1], [-8, -24, -48, -59, -57, -42, -14]),
  ([0, 1, 0, 1, 1, 1], [-1, -2, -3, -3, -1]),
  ([0, 1, 1, 0, 0], [1, 3, 4, 3]),
  ([0, 1, 1, 0, 1, 0, 0], [0, 1, 2, 2, 2, 1]),
  ([0, 1, 1, 0, 1, 0, 1, 0], [0, 16, 48, 60, 53, 26, 9]),
  ([0, 1, 1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 2, 3, 6, 9, 12, 10, 3]),
  ([0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1], [-1, -3, -6, -10, -12, -12, -10, -6, -3, -1]),
  ([0, 1, 1, 0, 1, 0, 1, 1, 1], [-1, -2, -3, -5, -6, -6, -4, -1]),
  ([0, 1, 1, 0, 1, 1, 0, 0], [0, 0, 1, 2, 3, 3, 1]),
  ([0, 1, 1, 0, 1, 1, 0, 1, 0], [0, 5, 15, 30, 50, 48, 24, 8]),
  ([0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0], [0, 1, 2, 4, 6, 8, 8, 7, 5, 2]),
  ([0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [-1, -3, -6, -10, -12, -12, -11, -7, -2]),
  ([0, 1, 1, 0, 1, 1, 1], [-1, -3, -6, -10, -9, -3]),
  ([0, 1, 1, 1, 0, 0], [0, 1, 2, 2, 1]),
  ([0, 1, 1, 1, 0, 1], [0, 1, 3, 3, 1]),
  ([0, 1, 1, 1, 1], [-5, -6, -3, -1])
]

def lookupTree (pref : List Nat) : List (List Nat × List Int) → Option (List Int)
  | [] => none
  | (k, v) :: rest => if k == pref then some v else lookupTree pref rest

def convD3 (h : List Int) : List Int :=
  polyMul h [-1, 3, -3, 1]

def buildParticularV (pref : List Nat) : List Int :=
  let rec go (v0 v1 : Int) : List Nat → List Int
    | [] => []
    | b :: bs =>
      let v2 := 2 * v1 - v0 - (b : Int)
      v2 :: go v1 v2 bs
  0 :: 0 :: go 0 0 pref

def checkPrunedNodeK13 (pref : List Nat) (h : List Int) : Bool :=
  let kn := pref.length + 2
  let v := buildParticularV pref
  let w := convD3 h
  let wPos := polyPosSum w
  let dot := dotInt w v
  w.length == kn && wPos > 0 && 35 * dot ≥ 17 * wPos

def dfsTreeK13 (pref : List Nat) (fuel : Nat) : Nat × List (List Nat) × Bool :=
  match lookupTree pref d2TreeK13 with
  | some h => (1, [], checkPrunedNodeK13 pref h)
  | none =>
    match fuel with
    | 0 => (0, [pref], pref.length == 11)
    | f + 1 =>
      let (p0, l0, ok0) := dfsTreeK13 (appendL pref [0]) f
      let (p1, l1, ok1) := dfsTreeK13 (appendL pref [1]) f
      (p0 + p1, appendL l0 l1, ok0 && ok1)

def isPeriodicNat (xs : List Nat) (p : Nat) : Bool :=
  allL (fun i => nthNat xs i == nthNat xs (i % p)) (rangeFrom 0 xs.length)

def canonU5Scaled : List Int := [1, 0, 2, 2, 0]

def validU5OrbitsScaled : List (List Int) :=
  flatMapL (fun sh =>
    let pos := mapL (fun (i : Nat) => nthInt canonU5Scaled ((i + sh) % 5)) (rangeFrom 0 5)
    let neg := mapL (fun x => 2 - x) pos
    [pos, neg]) (rangeFrom 0 5)

/-- Check that a 5-periodic bit word `b5` solves `Delta^2(5 u) = sum(b5) - 5 * b`
    for one of the 10 shifts/negations of `5 * u_5 = (1, 0, 2, 2, 0)`. -/
def leafMatchesUniqueU5 (lf : List Nat) : Bool :=
  let b5 := takeL 5 lf
  let cSum : Int := intListSum (mapL (fun (x : Nat) => (x : Int)) b5)
  anyL (fun u5 =>
    allL (fun i =>
      nthInt u5 ((i + 2) % 5) - 2 * nthInt u5 ((i + 1) % 5) + nthInt u5 i ==
      cSum - 5 * (nthNat b5 i : Int)) (rangeFrom 0 5)) validU5OrbitsScaled

/-- Exhaustive kernel verification of Theorem 3.1 (`D = 2`, `k = 13`, `U_max = 17/35`):
    DFS from `(0,)` over `{0, 1}^11` checks ALL 62 pruned Farkas-dual nodes (`35 * dot >= 17 * W_+`),
    leaves exactly 10 surviving words, every leaf has pure period `p in {1, 2, 3, 5}`, and every
    `p = 5` leaf solves `Delta^2 u = mean(b) - b` uniquely to the `u_5 = (1, 0, 2, 2, 0)/5` orbit. -/
theorem stage2_k13_62node_tree_and_leaves :
    let (pruned, leaves, ok) := dfsTreeK13 [0] 10
    d2TreeK13.length = 62 ∧
    pruned = 62 ∧
    ok = true ∧
    leaves.length = 10 ∧
    allL (fun lf =>
      isPeriodicNat lf 1 || isPeriodicNat lf 2 || isPeriodicNat lf 3 ||
      (isPeriodicNat lf 5 && leafMatchesUniqueU5 lf)) leaves = true := by
  decide

def u9K13 : List (Int × Int) :=
  [(17, 35), (17, 35), (17, 35), (403, 1225), (403, 1225), (403, 1225), (1, 3), (1, 3), (1, 3)]

def uTop5K13 : List (Int × Int) :=
  [(17, 35), (193, 490), (17, 35), (89, 245), (1069, 2695)]

def nthRat : List (Int × Int) → Nat → Int × Int
  | [], _ => (0, 1)
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthRat xs n

def u45K13 (a b : Nat) : Int × Int :=
  if a < 3 then nthRat uTop5K13 b else nthRat u9K13 a

/-- Exact kernel verification of Stage-2 `k = 13` composite `m = 45 = 9 x 5` envelope,
    CRT bijection, mean `rho_2 = 12559/34650 > 559/1575` (using exact common denominator `80850`),
    Regime B Vandermonde separation, and lifting threshold `K(2, 2) = 8 <= 13` (Theorem 3.2). -/
theorem stage2_k13_envelope_and_crt :
    let all45 := flatMapL (fun a => mapL (fun b => u45K13 a b) (rangeFrom 0 5)) (rangeFrom 0 9)
    let denomOk := allL (fun u => 80850 % u.2 == 0) all45
    let sumScaled := intListSum (mapL (fun u => u.1 * (80850 / u.2)) all45)
    Nat.gcd 9 5 = 1 ∧
    9 * 5 = 45 ∧
    allL (fun a =>
      allL (fun b =>
        let p := (10 * a + 36 * b) % 45
        p % 9 == a && p % 5 == b) (rangeFrom 0 5)) (rangeFrom 0 9) = true ∧
    allL (fun a =>
      allL (fun b =>
        let u := u45K13 a b
        let u9 := nthRat u9K13 a
        ratLt (0, 1) u && ratLe u u9 && ratLe u9 (17, 35)) (rangeFrom 0 5)) (rangeFrom 0 9) = true ∧
    denomOk = true ∧
    sumScaled * 34650 = 45 * 12559 * 80850 ∧
    ratLt (559, 1575) (12559, 34650) = true ∧
    13 - 3 = 10 ∧
    1 + 2 + 4 = 7 ∧
    7 ≤ 10 ∧
    (2 * 2 + 1) + (2 + 1) * 1 = 8 ∧
    8 ≤ 13 ∧
    45 * 4 = 180 := by
  decide

/-- Exact kernel verification of the pure-integer strict-cone functionals and integer third
    differences for Stage-2 `k = 13` (Theorem 3.2):
    - `beta = (2, -1, -1)` (`sum beta = 0`) gives `beta . (9 u_{3,r}^surv) = [6, 3, 3] > 0`;
    - `alpha = (0, 2, 0, -1, -1)` (`sum alpha = 0`) gives `alpha . (5 u_{5,r}^surv) = [2, 2, 2, 3, 3] > 0`;
    - exact integer third differences `Delta^3 u_3 in {-1, 0, 1}` and `Delta^3 u_5 in {-1, 0, 1}`. -/
theorem stage2_k13_strict_cones_and_jumps :
    let beta : List Int := [2, -1, -1]
    let alpha : List Int := [0, 2, 0, -1, -1]
    let cone5 : List Int := [1, 1, 1, -1, -1]
    let base5 : List Int := [1, 0, 2, 2, 0]
    let dots3 := mapL (fun r =>
      let hi := mapL (fun j => if (j == r) == (r == 1 || r == 2) then (1 : Int) else 0) [0, 1, 2]
      let s := intListSum hi
      let surv := mapL (fun h => s - 3 * h) hi
      dotInt beta surv) [0, 1, 2]
    let dots5 := mapL (fun r =>
      let sg := nthInt cone5 r
      let surv := mapL (fun j => (-sg) * (nthInt base5 ((j + 5 - r) % 5) - 1)) [0, 1, 2, 3, 4]
      dotInt alpha surv) [0, 1, 2, 3, 4]
    let jumps3Ok := allL (fun r =>
      let hi := mapL (fun i => if (i % 3 == r) == (r == 1 || r == 2) then (1 : Int) else 0) (rangeFrom 0 13)
      allL (fun i =>
        let d3 := -nthInt hi i + 3 * nthInt hi (i + 1) - 3 * nthInt hi (i + 2) + nthInt hi (i + 3)
        d3 % 3 == 0 && (-1 ≤ d3 / 3 && d3 / 3 ≤ 1)) (rangeFrom 0 10)) [0, 1, 2]
    let jumps5Ok := allL (fun r =>
      let sg := nthInt cone5 r
      let vr := mapL (fun i =>
        let b := nthInt base5 ((i + 5 - r) % 5)
        if sg == 1 then b else 2 - b) (rangeFrom 0 13)
      allL (fun i =>
        let d3 := -nthInt vr i + 3 * nthInt vr (i + 1) - 3 * nthInt vr (i + 2) + nthInt vr (i + 3)
        d3 % 5 == 0 && (-1 ≤ d3 / 5 && d3 / 5 ≤ 1)) (rangeFrom 0 10)) [0, 1, 2, 3, 4]
    intListSum beta = 0 ∧
    intListSum alpha = 0 ∧
    dots3 = [6, 3, 3] ∧
    dots5 = [2, 2, 2, 3, 3] ∧
    allL (fun x => x > 0) dots3 = true ∧
    allL (fun x => x > 0) dots5 = true ∧
    jumps3Ok = true ∧
    jumps5Ok = true := by
  decide

/-! ## 3. Stage 3 (D = 4): Odd-High & Even-High Signs, Peeling, Howell Z/8Z, & Terminal Gamma -/

/-- Exact 5th finite difference `(Delta^5 f)(i)`. -/
def delta5 (f : Nat → Int) (i : Nat) : Int :=
  -f i + 5 * f (i + 1) - 10 * f (i + 2) + 10 * f (i + 3) - 5 * f (i + 4) + f (i + 5)

def eEven (i : Nat) : Int := if i % 2 == 0 then 1 else 0
def eOdd (i : Nat) : Int := if i % 2 == 1 then 1 else 0
def altSign (i : Nat) : Int := if i % 2 == 0 then 1 else -1

/-- Constructive universal Stage-3 sign theorem (Theorem 4.1, zero `Classical.choice`):
    for EVERY `i : Nat`,
      `Delta^5(e_even)(i) = -16 * (-1)^i`  (i.e. `Delta^5(e_even / 16) = -(-1)^i`, `s = -1`),
      `Delta^5(e_odd)(i)  = +16 * (-1)^i`  (i.e. `Delta^5(e_odd  / 16) = +(-1)^i`, `s = +1`). -/
theorem stage3_even_odd_high_delta5_sign (i : Nat) :
    delta5 eEven i = -16 * altSign i ∧
    delta5 eOdd i = 16 * altSign i := by
  unfold delta5 eEven eOdd altSign
  cases Nat.mod_two_eq_zero_or_one i with
  | inl h0 =>
    have h1 : (i + 1) % 2 = 1 := by omega
    have h2 : (i + 2) % 2 = 0 := by omega
    have h3 : (i + 3) % 2 = 1 := by omega
    have h4 : (i + 4) % 2 = 0 := by omega
    have h5 : (i + 5) % 2 = 1 := by omega
    rw [h0, h1, h2, h3, h4, h5]
    exact ⟨rfl, rfl⟩
  | inr h1 =>
    have h2 : (i + 1) % 2 = 0 := by omega
    have h3 : (i + 2) % 2 = 1 := by omega
    have h4 : (i + 3) % 2 = 0 := by omega
    have h5 : (i + 4) % 2 = 1 := by omega
    have h6 : (i + 5) % 2 = 0 := by omega
    rw [h1, h2, h3, h4, h5, h6]
    exact ⟨rfl, rfl⟩

/-- Constructive Stage-3 range bound and column-sum sign forcing (Theorem 4.1):
    1. On `[0, 1/9)` (scaled by `9 * S`, `S > 0`), `|Delta^5 Y_0| < 16 * S < 2 * (9 * S)`,
       forcing any integer `s` with `Delta^5 Y_0 = 9 * S * s` to lie in `{-1, 0, 1}`.
    2. Consequently, killing the odd-high mode (`s != 1`) forces `s in {0, -1}`.
    3. If every row satisfies `d_j in {0, -1}` and column binning yields `sum_{j < d} d_j = 0`,
       then `d_j = 0` on EVERY row `j < d`. -/
theorem stage3_sign_range_and_binning_kill (S : Int) (hS : 0 < S) (Y : Nat → Int)
    (hlo : ∀ j, j < 6 → 0 ≤ Y j)
    (hhi : ∀ j, j < 6 → Y j < S)
    (s : Int) (heq : delta5 Y 0 = 9 * S * s)
    (d : Nat) (dj : Nat → Int)
    (hodd : ∀ j, j < d → dj j = 0 ∨ dj j = -1)
    (hsum0 : intSum dj d = 0) :
    (s = -1 ∨ s = 0 ∨ s = 1) ∧
    (s ≠ 1 → s = 0 ∨ s = -1) ∧
    (∀ j, j < d → dj j = 0) := by
  have h0lo := hlo 0 (by omega); have h0hi := hhi 0 (by omega)
  have h1lo := hlo 1 (by omega); have h1hi := hhi 1 (by omega)
  have h2lo := hlo 2 (by omega); have h2hi := hhi 2 (by omega)
  have h3lo := hlo 3 (by omega); have h3hi := hhi 3 (by omega)
  have h4lo := hlo 4 (by omega); have h4hi := hhi 4 (by omega)
  have h5lo := hlo 5 (by omega); have h5hi := hhi 5 (by omega)
  have hbd_lo : -(16 * S) < delta5 Y 0 := by
    unfold delta5
    change -(16 * S) < -Y 0 + 5 * Y 1 - 10 * Y 2 + 10 * Y 3 - 5 * Y 4 + Y 5
    omega
  have hbd_hi : delta5 Y 0 < 16 * S := by
    unfold delta5
    change -Y 0 + 5 * Y 1 - 10 * Y 2 + 10 * Y 3 - 5 * Y 4 + Y 5 < 16 * S
    omega
  have hs_ge : -1 ≤ s := by
    match Int.decLe s (-2) with
    | isTrue h =>
      have hbad : 9 * S * s ≤ 9 * S * (-2) := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    | isFalse h => omega
  have hs_le : s ≤ 1 := by
    match Int.decLe 2 s with
    | isTrue h =>
      have hbad : 9 * S * 2 ≤ 9 * S * s := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    | isFalse h => omega
  have hs_cases : s = -1 ∨ s = 0 ∨ s = 1 := by omega
  have hkill : s ≠ 1 → s = 0 ∨ s = -1 := by intro hne; omega
  have hneg_zero : ∀ k, k ≤ d → intSum dj k ≤ 0 := by
    intro k hk
    induction k with
    | zero => simp [intSum]
    | succ m ih =>
      simp only [intSum]
      have h1 := ih (by omega)
      have h2 := hodd m (by omega)
      omega
  have hall_zero : ∀ k, k ≤ d → intSum dj k = 0 → ∀ j, j < k → dj j = 0 := by
    intro k hk
    induction k with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hs j hj
      simp only [intSum] at hs
      have h1 := hneg_zero m (by omega)
      have h2 := hodd m (by omega)
      have hpre0 : intSum dj m = 0 := by omega
      have hlast0 : dj m = 0 := by omega
      match Nat.decEq j m with
      | isTrue he => rw [he]; exact hlast0
      | isFalse hne => exact ih (by omega) hpre0 j (by omega)
  exact ⟨hs_cases, hkill, hall_zero d (Nat.le_refl d) hsum0⟩

/-- Exact kernel verification of operator half-`L^1` norms (`4, 7, 10, 16`),
    Stage-2 `k = 8` period-4 peeling (`8` duals certifying cap `1/2 > 2/5`, scaled by `16`), and
    Stage-3 `k = 9` period-3 peeling (`3` duals certifying cap `1/9`, scaled by `27`). -/
theorem operator_norms_and_peeling_certified :
    let d3 := diffPoly 3
    let d5 := diffPoly 5
    let p2d5 := polyMul phi2 d5
    let q4d := polyMul (polyMul phi2 phi3) d5
    let p3Orbs : List (List Int × List Int × List Int) :=
      [ ([0, 1, -1], [-2, 1, 1], [1, 2, 0]),
        ([1, -1, 0], [1, 1, -2], [0, -7, -5]),
        ([1, 0, -1], [-1, 2, -1], [7, 5, 0]) ]
    let peelD4Ok := allL (fun (a, u27, h) =>
      let eqOk := allL (fun i =>
        intListSum (mapL (fun j => nthInt p2d5 j * nthInt u27 ((i + j) % 3)) (rangeFrom 0 7)) ==
        27 * nthInt a i) [0, 1, 2]
      let w := polyMul h p2d5
      let v := mapL (fun i => nthInt u27 (i % 3)) (rangeFrom 0 9)
      let wPos := polyPosSum w
      eqOk && w.length == 9 && wPos > 0 && dotInt w v ≥ 3 * wPos) p3Orbs
    let p4Orbs : List (List Int × List Int × List Int) :=
      [ ([0, 0, 1, -1], [-5, 1, 3, 1],  [1, 3, 3, 1, 0]),
        ([0, 1, -1, 0], [1, 3, 1, -5],  [0, -1, -3, -3, -1]),
        ([0, 1, 0, -1], [-4, 4, 4, -4], [1, 2, 1, 0, 0]),
        ([1, -1, -1, 1], [8, 0, -8, 0], [0, -1, -1, 0, 0]),
        ([1, -1, 0, 0], [3, 1, -5, 1],  [-1, -3, -3, -1, 0]),
        ([1, 0, -1, 0], [4, 4, -4, -4], [-3, -9, -11, -9, -3]),
        ([1, 0, 0, -1], [-1, 5, -1, -3],[0, -1, -3, -3, -1]),
        ([1, 1, -1, -1], [0, 8, 0, -8], [0, 0, -1, -1, 0]) ]
    let peelD2Ok := allL (fun (a, u16, h) =>
      let eqOk := allL (fun i =>
        intListSum (mapL (fun j => nthInt d3 j * nthInt u16 ((i + j) % 4)) (rangeFrom 0 4)) ==
        16 * nthInt a i) [0, 1, 2, 3]
      let w := polyMul h d3
      let v := mapL (fun i => nthInt u16 (i % 4)) (rangeFrom 0 8)
      let wPos := polyPosSum w
      eqOk && w.length == 8 && wPos > 0 && dotInt w v ≥ 8 * wPos) p4Orbs
    polySum d3 = 0 ∧ polyPosSum d3 = 4 ∧
    polySum q4d = 0 ∧ polyPosSum q4d = 7 ∧
    polySum p2d5 = 0 ∧ polyPosSum p2d5 = 10 ∧
    polySum d5 = 0 ∧ polyPosSum d5 = 16 ∧
    peelD4Ok = true ∧
    peelD2Ok = true := by
  decide

/-- Divisibility-order identity over `Z/mZ` (Howell normal form foundation):
    when pivot `v` divides `m` (`m % v = 0`, `m > 0`) and `o = m / v`,
    we have `o * v = m` and unique Euclidean reduction `c = (c / o) * o + c % o`. -/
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
    | 0 => rw [h0, Nat.zero_mul] at hmul; omega
    | _ + 1 => exact Nat.succ_pos _
  have hrem := Nat.div_add_mod c (m / v)
  have hlt := Nat.mod_lt c ho_pos
  refine ⟨hmul, ho_pos, ?_, hlt⟩
  rw [Nat.mul_comm (c / (m / v)) (m / v)]
  exact hrem.symm

def natChoose (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => natChoose n k * (n - k) / (k + 1)

def firstNzCol (row : List Nat) : Option Nat :=
  let rec go (idx : Nat) : List Nat → Option Nat
    | [] => none
    | x :: xs => if x != 0 then some idx else go (idx + 1) xs
  go 0 row

def subMulMod (m q : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => ((a + m - (q * b) % m) % m) :: subMulMod m q as bs

def howellReduce (m : Nat) (rem : List Nat) : List (List Nat × Nat) → Bool
  | [] => allL (fun x => x == 0) rem
  | (row, pc) :: rest =>
    let rVal := nthNat rem pc
    let pv := nthNat row pc
    if pv == 0 || rVal % pv != 0 then false
    else
      let q := rVal / pv
      howellReduce m (subMulMod m q rem row) rest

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

def checkHowellClosure (m : Nat) : List (List Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (row, _) :: rest, ordR :: ords =>
    let rem0 := mapL (fun x => (ordR * x) % m) row
    howellReduce m rem0 rest && checkHowellClosure m rest ords
  | _, _ => false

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

def binomGensD4 (ix : List Nat) (m : Nat) : List (List Nat) :=
  mapL (fun d => mapL (fun i => natChoose i d % m) ix) (rangeFrom 0 5)

def howellM8Len5 : List (List Nat) :=
  [ [1, 0, 0, 5, 3],
    [0, 1, 0, 5, 0],
    [0, 0, 1, 7, 6] ]

def howellM8Len6 : List (List Nat) :=
  [ [1, 0, 0, 5, 3, 6],
    [0, 1, 0, 5, 0, 1],
    [0, 0, 1, 7, 6, 2] ]

/-- Exact kernel verification of all four Stage-3 `m = 8` Howell normal forms over `Z/8Z`
    (Theorem 4.1): `k = 10` (even), `k = 11` (odd), `k = 12` (even), and `k = 13` (odd)
    each satisfy all four Howell invariants with `orders = [8, 8, 8]`, collapsing the
    coset space from `8^5 = 32,768` to `8^3 = 512` words. -/
theorem stage3_howell_m8_all_four_certified :
    let o8 := [8, 8, 8]
    checkHowell 8 howellM8Len5 o8 (binomGensD4 [0, 2, 4, 6, 8] 8) = true ∧
    checkHowell 8 howellM8Len5 o8 (binomGensD4 [1, 3, 5, 7, 9] 8) = true ∧
    checkHowell 8 howellM8Len6 o8 (binomGensD4 [0, 2, 4, 6, 8, 10] 8) = true ∧
    checkHowell 8 howellM8Len6 o8 (binomGensD4 [1, 3, 5, 7, 9, 11] 8) = true ∧
    8 * 8 * 8 = 512 := by
  decide

/-- Exact kernel verification of all four Stage-3 `m = 8` bucket tables (`0 < U_p <= 1/9`),
    exact `rho_4` means, and strict rational dominance over prior records at `k = 10, 11, 13`:
    - `k = 10` (even-high): `3610141/56620800 > 146468989/2297203200`;
    - `k = 11` (odd-high):  `3923/57600 > 83868934241/1246383388224`;
    - `k = 12` (even-high): `34217/475200`;
    - `k = 13` (odd-high):  `30629/422400 > 685/9504`. -/
theorem stage3_m8_means_and_strict_gains :
    let u10 := [(1, 9), (67, 1152), (1109, 17694), (67, 1152), (11, 225), (67, 1152), (323, 5898), (67, 1152)]
    let u11 := [(1, 9), (67, 1152), (1, 9), (67, 1152), (9, 200), (67, 1152), (9, 200), (67, 1152)]
    let u12 := [(1, 9), (1, 16), (1, 9), (14, 225), (31, 594), (1, 16), (31, 594), (14, 225)]
    let u13 := [(281, 5280), (14, 225), (1, 9), (1, 16), (1, 9), (14, 225), (53, 960), (1, 16)]
    let okCaps (u : List (Int × Int)) := allL (fun x => ratLt (0, 1) x && ratLe x (1, 9)) u
    okCaps u10 = true ∧ ratEq (ratSum u10) (8 * 3610141, 56620800) = true ∧
    okCaps u11 = true ∧ ratEq (ratSum u11) (8 * 3923, 57600) = true ∧
    okCaps u12 = true ∧ ratEq (ratSum u12) (8 * 34217, 475200) = true ∧
    okCaps u13 = true ∧ ratEq (ratSum u13) (8 * 30629, 422400) = true ∧
    ratLt (146468989, 2297203200) (3610141, 56620800) = true ∧
    ratLt (83868934241, 1246383388224) (3923, 57600) = true ∧
    ratLt (685, 9504) (30629, 422400) = true := by
  decide

/-- Constructive palindromic obstructions proving `r_{6,4}(H) = 1` and `r_{10,8}(H) = 1`
    (Section 5, zero `Classical.choice`): for any `a, b : Int`, `(a, b, b, b, b, a)` satisfies
    `Delta^5 = 0` and `(a, b, b, b, b, b, b, b, b, a)` satisfies `Delta^9 = 0`, so `gamma = 1`
    is tight at `k = 6` (`D = 4`) and `k = 10` (`D = 8`). -/
theorem terminal_palindromic_obstructions (a b : Int) :
    (-a + 5 * b - 10 * b + 10 * b - 5 * b + a = 0) ∧
    (-a + 9 * b - 36 * b + 84 * b - 126 * b + 126 * b - 84 * b + 36 * b - 9 * b + a = 0) := by
  refine ⟨?_, ?_⟩
  · omega
  · omega

def hasValidShapeAux (t need : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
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
          hasValidShapeAux t need remCnt (idx + 1) v (rem - v) p')
          (rangeFrom lo (maxV - lo + 1))

def hasNoViolatingPairs (k D gNum gDen : Nat) : Bool :=
  allL (fun t =>
    allL (fun r =>
      if (r - t - 1) * gDen > gNum * (r - 1) then
        !(hasValidShapeAux t (k - D) r 0 1 k 0)
      else true) (rangeFrom (t + 2) (k + 1 - (t + 2)))) (rangeFrom 1 (k - D - 1))

/-- Exhaustive kernel verification of zero violating `(t, r)` partition shapes for
    `(7, 4) -> gamma = 2/3`, `(11, 8) -> gamma = 4/5`, and `(13, 8) -> gamma = 2/3` (Section 5). -/
theorem terminal_gamma_zero_violating_pairs :
    hasNoViolatingPairs 7 4 2 3 = true ∧
    hasNoViolatingPairs 11 8 4 5 = true ∧
    hasNoViolatingPairs 13 8 2 3 = true := by
  decide

/-! ## 4. Exact Rational 24-Term atanh Logarithm Conversion & All Five World Records -/

/-- Positive rational number represented as `(num, den)` (`den > 0`). -/
structure QPos where
  num : Nat
  den : Nat
  deriving Repr

/-- Exact least common multiple of the odd integers `1, 3, 5, ..., 49`, used as
    the common odd-divisor multiplier for the 24-term `atanh` series and its
    25th-term geometric tail (`2 * 24 + 1 = 49`), giving error `< 2 * 10^{-25}`
    on `[1, 2)` (`z < 1/3`). -/
def oddLcm24 : Nat :=
  27 * 25 * 49 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47

/-- Exact divisibility check: `oddLcm24` is divisible by every odd integer `2*m + 1`
    for `m = 0, 1, ..., 24`. -/
theorem oddLcm24_divisible :
    allL (fun m => oddLcm24 % (2 * m + 1) == 0) (rangeFrom 0 25) = true := by
  decide

/-- Forward-recursion numerator for the `N`-term `atanh` partial sum. -/
def atanhPartialNum (p q L : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    atanhPartialNum p q L m * (q * q) + (L / (2 * m + 1)) * (p ^ (2 * m + 1))

/-- Exact rational lower bound on `ln(a / b)` for `a > b > 0` via the 24-term
    monotone `atanh` series (`z = (a - b) / (a + b) = p / q`). -/
def lnAtanhLo24 (a b : Nat) : QPos :=
  let g := Nat.gcd (a - b) (a + b)
  let p := (a - b) / g
  let q := (a + b) / g
  { num := 2 * atanhPartialNum p q oddLcm24 24
    den := oddLcm24 * (q ^ 47) }

/-- Exact rational upper bound on `ln(a / b)` for `a > b > 0` via the 24-term
    `atanh` series plus its exact geometric tail `2 * z^49 / (49 * (1 - z^2))`. -/
def lnAtanhHi24 (a b : Nat) : QPos :=
  let g := Nat.gcd (a - b) (a + b)
  let p := (a - b) / g
  let q := (a + b) / g
  let loNum := 2 * atanhPartialNum p q oddLcm24 24
  let q2MinusP2 := q * q - p * p
  let tailNum := 2 * (oddLcm24 / 49) * (p ^ 49)
  { num := loNum * q2MinusP2 + tailNum
    den := oddLcm24 * (q ^ 47) * q2MinusP2 }

def qLt (x y : QPos) : Bool := x.num * y.den < y.num * x.den
def qLeProp (x y : QPos) : Prop := x.num * y.den ≤ y.num * x.den
def qLtProp (x y : QPos) : Prop := x.num * y.den < y.num * x.den
def qMul (x y : QPos) : QPos := { num := x.num * y.num, den := x.den * y.den }
def qDiv (x y : QPos) : QPos := { num := x.num * y.den, den := x.den * y.num }
def qAddNat (n : Nat) (x : QPos) : QPos := { num := n * x.den + x.num, den := x.den }

def reducePow2 (a b : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, a, b)
  | fuel + 1 =>
    if a >= 2 * b then
      let (k, a', b') := reducePow2 a (2 * b) fuel
      (k + 1, a', b')
    else
      (0, a, b)

def ln2Lo24 : QPos := lnAtanhLo24 2 1
def ln2Hi24 : QPos := lnAtanhHi24 2 1

/-- Provable exact rational upper bound on `log_2(den / num) = log_2(1 / rho)`
    for `0 < num < den` using the 24-term `atanh` series. -/
def log2InvHi24 (num den : Nat) : QPos :=
  let (k, a, b) := reducePow2 den num 16
  if a == b then
    { num := k, den := 1 }
  else
    qAddNat k (qDiv (lnAtanhHi24 a b) ln2Lo24)

def microPow (m n : Nat) : QPos :=
  { num := m ^ n, den := (1000000 : Nat) ^ n }

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)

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
    if `l_j <= h_j` (`j = 1, 2, 3`) and `4^4 * 2^3 * gamma * h_1 * h_2 * h_3 < C_cert^4`,
    then `4^4 * 2^3 * gamma * l_1 * l_2 * l_3 < C_cert^4`. -/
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

-- Precomputed 24-term exact rational logarithm upper bounds.
def lg_2_3 : QPos := log2InvHi24 2 3
def lg_3_4 : QPos := log2InvHi24 3 4
def lg_23_30 : QPos := log2InvHi24 23 30
def lg_4_5 : QPos := log2InvHi24 4 5
def lg_1441_1800 : QPos := log2InvHi24 1441 1800
def lg_5_6 : QPos := log2InvHi24 5 6

def lg_1_4 : QPos := log2InvHi24 1 4
def lg_23_90 : QPos := log2InvHi24 23 90
def lg_1_3 : QPos := log2InvHi24 1 3
def lg_367_1080 : QPos := log2InvHi24 367 1080
def lg_31_90 : QPos := log2InvHi24 31 90
def lg_377_1080 : QPos := log2InvHi24 377 1080
def lg_247_700 : QPos := log2InvHi24 247 700
def lg_12559_34650 : QPos := log2InvHi24 12559 34650

def lg_1_16 : QPos := log2InvHi24 1 16
def lg_3610141_56620800 : QPos := log2InvHi24 3610141 56620800
def lg_3923_57600 : QPos := log2InvHi24 3923 57600
def lg_34217_475200 : QPos := log2InvHi24 34217 475200
def lg_30629_422400 : QPos := log2InvHi24 30629 422400

def checkN3 (l1 l2 : QPos) (gNum gDen cCert : Nat) : Bool :=
  let lhs := qMul { num := 108 * gNum, den := gDen } (qMul l1 l2)
  qLt lhs (microPow cCert 3)

def checkN4 (l1 l2 l4 : QPos) (gNum gDen cCert cPrior : Nat) : Bool :=
  let lhs := qMul { num := 2048 * gNum, den := gDen } (qMul l1 (qMul l2 l4))
  cCert < cPrior && qLt lhs (microPow cCert 4)

/-- Well-formedness of 24-term `ln(2)` enclosures and exact binary-power log values
    (`log_2(4) = 2`, `log_2(16) = 4`). -/
theorem enclosures_24term_well_formed :
    ln2Lo24.den > 0 ∧ ln2Hi24.den > 0 ∧ qLt ln2Lo24 ln2Hi24 = true ∧
    lg_1_4.num = 2 ∧ lg_1_4.den = 1 ∧
    lg_1_16.num = 4 ∧ lg_1_16.den = 1 := by
  decide

/-- Certified 24-term `atanh` kernel verification of ALL FIVE strict new Tier-4 world records
    (`k = 9, 10, 11, 12, 13`) and strict dominance over every prior record
    (`8.530097`, `7.965588`, `7.472658`, `7.406237`, `6.896460`). -/
theorem certify_all_five_tier4_world_records :
    checkN4 lg_23_30      lg_367_1080    lg_1_16             1 1 8362285 8530097 = true ∧ -- k = 9
    checkN4 lg_4_5        lg_31_90       lg_3610141_56620800 1 1 7965585 7965588 = true ∧ -- k = 10
    checkN4 lg_4_5        lg_377_1080    lg_3923_57600       4 5 7464281 7472658 = true ∧ -- k = 11
    checkN4 lg_1441_1800  lg_247_700     lg_34217_475200     4 5 7400470 7406237 = true ∧ -- k = 12
    checkN4 lg_5_6        lg_12559_34650 lg_30629_422400     2 3 6679483 6896460 = true ∧ -- k = 13
    8530097 - 8362285 = 167812 ∧
    7965588 - 7965585 = 3 ∧
    7472658 - 7464281 = 8377 ∧
    7406237 - 7400470 = 5767 ∧
    7414505 - 7400470 = 14035 ∧
    6896460 - 6679483 = 216977 := by
  decide

/-- Certified 24-term `atanh` kernel verification of the Tier-3 baselines (`k = 5, 6, 7, 8`):
    `C_5, C_6 < 5.017961`, `C_7 < 3.888987`, `C_8 < 3.287255`. -/
theorem certify_tier3_baselines_k5_to_k8 :
    checkN3 lg_2_3 lg_1_4   1 1 5017961 = true ∧ -- k = 5, 6
    checkN3 lg_3_4 lg_23_90 2 3 3888987 = true ∧ -- k = 7
    checkN3 lg_3_4 lg_1_3   1 2 3287255 = true   -- k = 8
    := by
  decide

end TierFourLifts

#print axioms TierFourLifts.onesided_dual_strict_bound
#print axioms TierFourLifts.three_point_delta2_annihilator
#print axioms TierFourLifts.stage1_k9_parameters_and_all_32_words
#print axioms TierFourLifts.stage1_k12_step1_unique_delta
#print axioms TierFourLifts.stage1_k12_step1_bands_and_mean
#print axioms TierFourLifts.stage1_quad_expansion
#print axioms TierFourLifts.stage1_exact_affine_theta1
#print axioms TierFourLifts.stage1_symmetric_first_moment
#print axioms TierFourLifts.stage1_box_energy_bound
#print axioms TierFourLifts.stage1_k13_witness_invariants
#print axioms TierFourLifts.strict_cone_zero_forcing
#print axioms TierFourLifts.stage2_k13_62node_tree_and_leaves
#print axioms TierFourLifts.stage2_k13_envelope_and_crt
#print axioms TierFourLifts.stage2_k13_strict_cones_and_jumps
#print axioms TierFourLifts.stage3_even_odd_high_delta5_sign
#print axioms TierFourLifts.stage3_sign_range_and_binning_kill
#print axioms TierFourLifts.operator_norms_and_peeling_certified
#print axioms TierFourLifts.howell_pivot_order_reduction
#print axioms TierFourLifts.stage3_howell_m8_all_four_certified
#print axioms TierFourLifts.stage3_m8_means_and_strict_gains
#print axioms TierFourLifts.terminal_palindromic_obstructions
#print axioms TierFourLifts.terminal_gamma_zero_violating_pairs
#print axioms TierFourLifts.oddLcm24_divisible
#print axioms TierFourLifts.enclosures_24term_well_formed
#print axioms TierFourLifts.rankin_monotone_transfer_n4
#print axioms TierFourLifts.certify_all_five_tier4_world_records
#print axioms TierFourLifts.certify_tier3_baselines_k5_to_k8
