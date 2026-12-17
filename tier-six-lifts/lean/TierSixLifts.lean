import Init

namespace TierSixLifts

/-!
# Standalone Mathlib-Free Lean 4.33.1 Checks for Tier-6 Progression-Free Lifts (k = 33..64)

Constructive and kernel-decided verification (zero `Classical.choice`, zero
unproven placeholders, purely kernel-checked) of:
1. Stage 1 (D = 1):
   - Constructive exact-affine quadratic cancellation at theta = 1.
   - Constructive double-reflection involution `(a, b, s) <-> (a_dual, b, s_dual)` proving
     involution symmetry and exact residue/coordinate preservation across all `(p, c, s)`.
   - Exact lift moduli `M_9 = M_10 = 2520`, denominators `L_den(31) = 2520`,
     `L_den(38) = 27720`, thresholds `K(1, 9) = 57`, `K(1, 10) = 65`, and complete
     matched-knot grid verification for `k = 31` (`N = 54`) and `k = 38` (`N = 64`).
2. Stage 2 (D = 2):
   - Constructive Binary-Ternary range theorem above `1/2` (`Case 1: b in {0, 1}`,
     `Case 2: b in {-1, 0, 1}`) and general two-sided unequal-interval strict dual bound.
   - Fine-Wilf overlap bounds for all 3 BT trees (`4/7`, `7/12`, `8/13`), exact `K_disj`
     thresholds (`32`, `44`, `62`), all 6 classified `p_kill` orbits (`p = 8, 7, 6`), and
     all 7 two-sided bucket tables strictly beating Donahue's `11/24`.
3. Stage 3 (D = 4):
   - Exact `Q_4 = Phi_2 Phi_3 Delta^4` half-L^1 norm (`L = 4`), multiplicative root-of-unity
     lifting thresholds `K(4, {2, 3}) = 26` and `K(4, {2, 3, 5}) = 58`, `Q_4` period-5
     circulant action on all 3 binary span-`1/5` orbits of `p = 5`, and full kernel DFS
     certification of the entire 29-node `Q_4` binary tree on `[0, 1/5)`.
4. Stage 4 (D = 8):
   - Constructive Lemma 5.1 scale-invariant `q = 2` peeling contradiction and Theorem 5.3
     Parity-Shift Orbit-2 classification (`b = (m, 1 - m, m - 1, -m)`, `|2m - 1| >= 3`).
   - Full Regime-I 5-step repeated-root peeling, `Q_sl3 = Phi_2^3 Delta^9` slicer (`L = 84`,
     circulant `[0, 81, -81]`), all 12 monotone mixed-`(u_2 + u_3)` duals at `k = 33`,
     `K_disj(8, {2, 3}) = 44`, `K_disj(8, {2}) = 26`, and exact means (`7421/583200`,
     `37249/2916000`, `13/800`).
   - Complete end-to-end kernel certification of Regime II (`rho_8 = 1/25` at `k = 46 = K(8, {2, 3})`):
     `q = 7` peel, Parity-Shift `q = 4` orbit classification + all 9 duals (including
     `h_p4_large` with exact ratio `181/4` and `181/12 <= 25`), all 25 `Phi_5` duals at exact
     cap `25/1`, `q = 3` peel, and `h_p2` dual (`118/5 <= 25`).
   - Constructive Howell pivot-order theorem and exact `Z/27Z` Howell normal forms
     (`orders = [27, 27, 27, 3]`, `59,049` words) for `k = 33` and `k = 39`.
5. Stage 5 (D = 16):
   - Exact `P_0` degree `47 < 50` (`L = 492`), all 7 repeated-root peels (`L <= 3014 <= 3280`),
     `h_p2_16` (`1621073/513 <= 6561/2`), `Q_SL16 = Phi_2^6 Delta^17` (`L = 6946`, circulant
     `[6561, 0, -6561]`), all 6 non-minimal `u_3` duals at exact cap `6561/2`, `K(16, {2}) = 50`,
     all 6 Stage-5 lift means strictly beating `1/6561`, and exact `Z/3Z` Howell normal forms
     (`orders = [3,3,3,3,3,3,3]`, `2,187` words) for `k = 50` and `k = 62`.
6. Stage 6 (D = 32):
   - Lucas-Lehmer primality of the Mersenne prime `P_61 = 2^61 - 1`, exact `2^32 < P_61`
     and `62 < P_61` non-wraparound/invertibility bounds.
   - Exhaustive `F_11` classification on `L in {5, 6}` (trivial `ker(Delta^3)`, zero
     rank-`<= 1` 4-colorings, unique `(1 : 2 : 8) mod 11` ratio class, exact `M6` and `M5`).
   - Exact automated shape coverage across all Stage-6 thresholds (`k = 37..63`), explicit
     verification of Donahue's uncovered `(1, 8)` gap shapes at `k = 39, 40`, `k = 63` Case-2
     Diophantine emptiness, and constructive `k = 64 -> 1/2` even-endpoint graph algebra.
7. Master Tier-6 Rankin Certification (ALL 32/32 World Records `k = 33..64`):
   - Exact 24-term `atanh` rational enclosures (`oddLcm24_divisible`), constructive Tier-6
     Rankin monotone transfer, strict certification of ALL 32/32 Tier-6 world records
     `C_33 < 18.939776` down to `C_64 < 14.373336` beating Donahue on every length, and
     strict `> 57.65%` reduction below O'Bryant's `6 * 2^(5/2)` at `k = 64`.
-/

/-! ## 0. Lightweight Structural Helpers -/

def intSum (f : Nat -> Int) : Nat -> Int
  | 0 => 0
  | k + 1 => intSum f k + f k

def allL {a : Type} (p : a -> Bool) : List a -> Bool
  | [] => true
  | x :: xs => if p x then allL p xs else false

def anyL {a : Type} (p : a -> Bool) : List a -> Bool
  | [] => false
  | x :: xs => if p x then true else anyL p xs

def mapL {a b : Type} (f : a -> b) : List a -> List b
  | [] => []
  | x :: xs => f x :: mapL f xs

def appendL {a : Type} : List a -> List a -> List a
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

def flatMapL {a b : Type} (f : a -> List b) : List a -> List b
  | [] => []
  | x :: xs => appendL (f x) (flatMapL f xs)

def rangeFrom (start : Nat) : Nat -> List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

def nthNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

def nthInt : List Int -> Nat -> Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthInt xs n

def containsNatL (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => if x == y then true else containsNatL x ys

def insertUniqueNat (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys => if x == y then y :: ys else y :: insertUniqueNat x ys

def dedupNat : List Nat -> List Nat
  | [] => []
  | x :: xs => insertUniqueNat x (dedupNat xs)

def polyAdd : List Int -> List Int -> List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyMul (a b : List Int) : List Int :=
  match a with
  | [] => []
  | c :: cs => polyAdd (mapL (fun x => c * x) b) (0 :: polyMul cs b)

def diffPoly : Nat -> List Int
  | 0 => [1]
  | d + 1 => polyMul (diffPoly d) [-1, 1]

def phiPoly : Nat -> List Int
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 4 => [1, 0, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 7 => [1, 1, 1, 1, 1, 1, 1]
  | 11 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | _ => [1]

def phiDeg (q : Nat) : Nat := (phiPoly q).length - 1

def buildCycPoly (D : Nat) (factors : List Nat) : List Int :=
  let rec go (acc : List Int) : List Nat -> List Int
    | [] => acc
    | q :: qs => go (polyMul acc (phiPoly q)) qs
  go (diffPoly (D + 1)) factors

def polySum : List Int -> Int
  | [] => 0
  | x :: xs => x + polySum xs

def polyPosSum : List Int -> Int
  | [] => 0
  | x :: xs => (if x > 0 then x else 0) + polyPosSum xs

def polyHalfL1Ok (p : List Int) (L : Int) : Bool :=
  polySum p == 0 && polyPosSum p == L

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def intAbs (x : Int) : Int := if x < 0 then -x else x

def ratAdd (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def ratEq (a b : Int × Int) : Bool :=
  a.1 * b.2 == b.1 * a.2

def ratLe (a b : Int × Int) : Bool :=
  a.1 * b.2 <= b.1 * a.2

def ratLt (a b : Int × Int) : Bool :=
  a.1 * b.2 < b.1 * a.2

def eulerPhi (n : Nat) : Nat :=
  let rec go (a : Nat) : Nat -> Nat
    | 0 => 0
    | rem + 1 => (if Nat.gcd a n == 1 then 1 else 0) + go (a + 1) rem
  go 1 n

def lcmList : List Nat -> Nat
  | [] => 1
  | x :: xs => Nat.lcm x (lcmList xs)

/-- Exact disjoint-period sum-of-squares lifting threshold `K_disj(D, P)` for divisor-closed `P`. -/
def KDisj (D : Nat) (periods : List Nat) : Nat :=
  let rec sumPhi : List Nat -> Nat
    | [] => 0
    | p :: ps => (if p > 1 then eulerPhi p else 0) + sumPhi ps
  (2 * D + 1) + (D + 1) * sumPhi periods

/-- Exact mixed-period sum-of-squares lifting threshold `K(D, P)` computed directly
    from the multiplicative closure `U` and `U_cross` on roots of unity of order `lcm(P)`. -/
def KMixedSimple (D : Nat) (periods : List Nat) : Nat :=
  let M := lcmList periods
  let U := dedupNat (flatMapL (fun p =>
    let step := M / p
    mapL (fun a => (a * step) % M) ((rangeFrom 1 (p - 1)).filter (fun a => Nat.gcd a p == 1))) periods)
  let Ucross := dedupNat (flatMapL (fun x =>
    (mapL (fun y => (x + y) % M) U).filter (fun z => z != 0 && !(containsNatL z U))) U)
  (2 * D + 1) + (D + 1) * U.length + Ucross.length

def fastChoose (n k : Nat) : Nat :=
  let rec go (i acc : Nat) : Nat -> Nat
    | 0 => acc
    | rem + 1 => go (i + 1) ((acc * (n - i)) / (i + 1)) rem
  go 0 1 k

/-! ## 1. Stage 1 (D = 1): Matched-Knot Quadratic Tests & Double-Reflection Involution -/

private theorem quad_expand_int (a b i u h : Int) :
    (a + b * i + u - h) * (a + b * i + u - h) =
    a * a + (b * b) * (i * i) + (2 * a * b) * i +
    (2 * a) * (u - h) + (2 * b) * (i * (u - h)) + (u - h) * (u - h) := by
  have h0 : a + b * i + u - h = (a + b * i) + (u - h) := by omega
  rw [h0, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : (b * i) * (b * i) = (b * b) * (i * i) := by
    rw [Int.mul_assoc, Int.mul_left_comm i b i, ← Int.mul_assoc]
  have h2 : a * (b * i) + (b * i) * a = (2 * a * b) * i := by
    have c1 : (b * i) * a = a * (b * i) := Int.mul_comm (b * i) a
    rw [c1, ← Int.mul_assoc a b i]
    have c2 : a * b * i + a * b * i = (2 * (a * b)) * i := by
      have t : (2 : Int) * (a * b) = a * b + a * b := by omega
      rw [t, Int.add_mul]
    rw [c2, ← Int.mul_assoc 2 a b]
  have h3 : a * (u - h) + (u - h) * a = (2 * a) * (u - h) := by
    rw [Int.mul_comm (u - h) a]
    have t : (2 : Int) * a = a + a := by omega
    rw [t, Int.add_mul]
  have h4 : (b * i) * (u - h) + (u - h) * (b * i) = (2 * b) * (i * (u - h)) := by
    rw [Int.mul_comm (u - h) (b * i), Int.mul_assoc b i (u - h)]
    have t : (2 : Int) * b = b + b := by omega
    rw [t, Int.add_mul]
  have h5 : (u - h) * (a + b * i) = (u - h) * a + (u - h) * (b * i) := Int.mul_add (u - h) a (b * i)
  rw [Int.mul_add (u - h) (a + b * i) (u - h), h5, h1]
  omega

private theorem intSum_add (f g : Nat -> Int) (k : Nat) :
    intSum (fun i => f i + g i) k = intSum f k + intSum g k := by
  induction k with
  | zero => simp [intSum]
  | succ m ih => simp only [intSum, ih]; omega

private theorem intSum_const_mul (c : Int) (f : Nat -> Int) (k : Nat) :
    intSum (fun i => c * f i) k = c * intSum f k := by
  induction k with
  | zero => simp [intSum]
  | succ m ih => simp only [intSum, ih, Int.mul_add]

/-- Constructive exact-affine cancellation at `theta = 1` (Section 2, Theorem 2.2):
    when `sum w_i = 0` and `sum i * w_i = 0`, subtracting `eta * b^2` cancels all
    nonlinear `a^2`, `b^2`, and `a*b` terms identically, leaving an affine function of `(a, b)`. -/
theorem stage1_exact_affine_theta1 (k : Nat) (w u : Nat -> Int) (a b h : Int)
    (hw0 : intSum w k = 0)
    (hw1 : intSum (fun i => (i : Int) * w i) k = 0) :
    intSum (fun i => w i * ((a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h))) k -
      intSum (fun i => ((i : Int) * (i : Int)) * w i) k * (b * b) =
    (2 * a) * intSum (fun i => w i * (u i - h)) k +
    (2 * b) * intSum (fun i => w i * ((i : Int) * (u i - h))) k +
    intSum (fun i => w i * ((u i - h) * (u i - h))) k := by
  have hterm : ∀ i,
      w i * ((a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h)) =
      (a * a) * w i +
      (b * b) * (((i : Int) * (i : Int)) * w i) +
      (2 * a * b) * ((i : Int) * w i) +
      (2 * a) * (w i * (u i - h)) +
      (2 * b) * (w i * ((i : Int) * (u i - h))) +
      w i * ((u i - h) * (u i - h)) := by
    intro i
    rw [quad_expand_int a b (i : Int) (u i) h]
    simp only [Int.mul_add]
    have e1 : w i * (a * a) = (a * a) * w i := Int.mul_comm _ _
    have e2 : w i * (b * b * ((i : Int) * (i : Int))) = (b * b) * (((i : Int) * (i : Int)) * w i) := by
      rw [Int.mul_comm (w i), Int.mul_assoc, Int.mul_comm ((i : Int) * (i : Int)) (w i)]
    have e3 : w i * (2 * a * b * (i : Int)) = (2 * a * b) * ((i : Int) * w i) := by
      rw [Int.mul_comm (w i), Int.mul_assoc, Int.mul_comm (i : Int) (w i)]
    have e4 : w i * (2 * a * (u i - h)) = (2 * a) * (w i * (u i - h)) := by
      rw [← Int.mul_assoc, Int.mul_comm (w i) (2 * a), Int.mul_assoc]
    have e5 : w i * (2 * b * ((i : Int) * (u i - h))) = (2 * b) * (w i * ((i : Int) * (u i - h))) := by
      rw [← Int.mul_assoc, Int.mul_comm (w i) (2 * b), Int.mul_assoc]
    rw [e1, e2, e3, e4, e5]
  have hsum : intSum (fun i => w i * ((a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h))) k =
      (a * a) * intSum w k +
      (b * b) * intSum (fun i => ((i : Int) * (i : Int)) * w i) k +
      (2 * a * b) * intSum (fun i => (i : Int) * w i) k +
      (2 * a) * intSum (fun i => w i * (u i - h)) k +
      (2 * b) * intSum (fun i => w i * ((i : Int) * (u i - h))) k +
      intSum (fun i => w i * ((u i - h) * (u i - h))) k := by
    have heq : ∀ n, intSum (fun i => w i * ((a + b * (i : Int) + u i - h) * (a + b * (i : Int) + u i - h))) n =
        intSum (fun i =>
          (a * a) * w i +
          (b * b) * (((i : Int) * (i : Int)) * w i) +
          (2 * a * b) * ((i : Int) * w i) +
          (2 * a) * (w i * (u i - h)) +
          (2 * b) * (w i * ((i : Int) * (u i - h))) +
          w i * ((u i - h) * (u i - h))) n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => simp only [intSum, ih, hterm m]
    rw [heq k]
    simp only [intSum_add, intSum_const_mul]
  rw [hsum, hw0, hw1, Int.mul_zero, Int.mul_zero]
  have hcomm : intSum (fun i => ((i : Int) * (i : Int)) * w i) k * (b * b) =
      (b * b) * intSum (fun i => ((i : Int) * (i : Int)) * w i) k := Int.mul_comm _ _
  rw [hcomm]
  omega

private theorem emod_sub_cancel (x y p : Int) : (x - y % p) % p = (x - y) % p := by
  have h1 := Int.sub_emod x (y % p) p
  have h2 := Int.sub_emod x y p
  rw [Int.emod_emod] at h1
  rw [h1, ← h2]

private theorem emod_add_cancel (x y p : Int) : (x + y % p) % p = (x + y) % p := by
  have h1 := Int.add_emod x (y % p) p
  have h2 := Int.add_emod x y p
  rw [Int.emod_emod] at h1
  rw [h1, ← h2]

private theorem sub_range_of_lt {p r : Int} (hr0 : 0 <= r) (hrp : r < p) :
    0 <= p - 1 - r ∧ p - 1 - r < p :=
  ⟨by omega, by omega⟩

/-- Constructive Stage-1 double-reflection involution (Section 2, Lemma 2.1):
    for any integer `p > 0`, `c, k, s, i : Int`, defining `sDual = (-1 - c*(k-1) - s) mod p`:
    (1) `sDual` is an exact involution on `[0, p)`;
    (2) `(p - 1) - ((c * (k - 1 - i) + s) mod p) = (c * i + sDual) mod p`;
    (3) the reflected coordinate `rhoP - (aP + bP * (k - 1 - i) + u_{k-1-i})` equals
        `aDualP + bP * i + uDual_i` identically (keeping `bP >= 0` fixed). -/
theorem stage1_double_reflection_involution
    (p c k s i rhoP aP bP : Int) (hp : 0 < p) (hs0 : 0 <= s) (hsp : s < p) :
    let sDual := (-1 - c * (k - 1) - s) % p
    let sDual2 := (-1 - c * (k - 1) - sDual) % p
    let uRev := (c * (k - 1 - i) + s) % p
    let uDual := (c * i + sDual) % p
    let aDualP := rhoP - aP - bP * (k - 1) - (p - 1)
    sDual2 = s ∧
    (p - 1) - uRev = uDual ∧
    rhoP - (aP + bP * (k - 1 - i) + uRev) = aDualP + bP * i + uDual := by
  dsimp
  have hpne : p ≠ 0 := by omega
  have hinv : (-1 - c * (k - 1) - (-1 - c * (k - 1) - s) % p) % p = s := by
    rw [emod_sub_cancel]
    have hsEq : -1 - c * (k - 1) - (-1 - c * (k - 1) - s) = s := by omega
    rw [hsEq, Int.emod_eq_of_lt hs0 hsp]
  have hres : p - 1 - (c * (k - 1 - i) + s) % p = (c * i + (-1 - c * (k - 1) - s) % p) % p := by
    have hlo : 0 <= (c * (k - 1 - i) + s) % p := Int.emod_nonneg _ hpne
    have hhi : (c * (k - 1 - i) + s) % p < p := Int.emod_lt_of_pos _ hp
    have hrng := sub_range_of_lt hlo hhi
    have h_lhs_mod : (p - 1 - (c * (k - 1 - i) + s) % p) % p =
                     p - 1 - (c * (k - 1 - i) + s) % p :=
      Int.emod_eq_of_lt hrng.1 hrng.2
    rw [← h_lhs_mod, emod_sub_cancel, emod_add_cancel]
    have hdiff : (p - 1 - (c * (k - 1 - i) + s)) =
                 (c * i + (-1 - c * (k - 1) - s)) + p := by
      have hm : c * (k - 1 - i) = c * (k - 1) - c * i := Int.mul_sub c (k - 1) i
      clear hinv hlo hhi hrng h_lhs_mod hp hs0 hsp hpne
      omega
    rw [hdiff, Int.add_emod_right]
  have hcoord :
      rhoP - (aP + bP * (k - 1 - i) + (c * (k - 1 - i) + s) % p) =
      rhoP - aP - bP * (k - 1) - (p - 1) + bP * i + (c * i + (-1 - c * (k - 1) - s) % p) % p := by
    rw [← hres]
    have hm : bP * (k - 1 - i) = bP * (k - 1) - bP * i := Int.mul_sub bP (k - 1) i
    clear hinv hres hp hs0 hsp hpne
    generalize (c * (k - 1 - i) + s) % p = ur
    omega
  exact ⟨hinv, hres, hcoord⟩

def s1TInt31 : List Nat := [0, 28, 63, 108, 168, 252, 280, 308, 315, 360, 378, 420, 468, 504, 560, 588, 630, 693, 720, 756, 828, 840, 868, 945, 1008, 1080, 1120, 1148, 1188, 1260, 1323, 1400, 1428, 1440, 1512, 1548, 1575, 1638, 1680, 1708, 1764, 1800, 1848, 1890, 1908, 1953, 1960, 1988, 2016, 2100, 2160, 2205, 2240, 2268]
def s1TInt38 : List Nat := [0, 252, 560, 945, 1440, 2100, 2772, 3024, 3080, 3465, 3640, 3960, 4410, 4620, 5400, 5544, 5796, 6160, 6720, 6930, 7875, 7920, 8316, 8568, 9240, 9360, 9800, 10395, 11088, 11340, 11880, 12320, 12880, 13320, 13860, 14112, 14805, 15400, 15840, 15960, 16632, 16884, 17280, 17325, 18270, 18480, 19040, 19404, 19656, 19800, 20580, 20790, 21240, 21560, 21735, 22120, 22176, 22428, 23100, 23760, 24255, 24640, 24948, 25200]

def checkStage1Grid (r Lden Rint : Nat) (T : List Nat) : Bool :=
  let nK := T.length
  let endsOk := nK >= 2 && nthNat T 0 == 0 && nthNat T (nK - 1) == Rint
  let monoOk := allL (fun g => nthNat T g < nthNat T (g + 1)) (rangeFrom 0 (nK - 1))
  let symOk := allL (fun g => nthNat T g + nthNat T (nK - 1 - g) == Rint) (rangeFrom 0 nK)
  let matchedOk := allL (fun p =>
    Lden % p == 0 &&
    let step := Lden / p
    allL (fun j =>
      let x := j * step
      if x <= Rint then containsNatL x T && containsNatL (Rint - x) T else true)
      (rangeFrom 1 (p - 1)))
    (rangeFrom 2 (r - 1))
  endsOk && monoOk && symOk && matchedOk

/-- Exact kernel verification of Stage-1 `r = 9` (`k = 31`, `rho_1 = 9/10`, `N = 54`) and
    `r = 10` (`k = 38`, `rho_1 = 10/11`, `N = 64`) matched-knot grids, lift moduli
    `M_9 = M_10 = 2520`, denominators `L_den(31) = 2520`, `L_den(38) = 27720`, and
    lifting threshold savings `K(1, 9) = 57` (`-26` lengths) and `K(1, 10) = 65` (`-27` lengths). -/
theorem stage1_r9_r10_grids_and_parameters :
    lcmList [1, 2, 3, 4, 5, 6, 7, 8, 9] = 2520 ∧
    lcmList [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = 2520 ∧
    11 * 2520 = 27720 ∧
    KDisj 1 [2, 3, 4, 5, 6, 7, 8, 9] = 57 ∧
    KDisj 1 [2, 3, 4, 5, 6, 7, 8, 9, 10] = 65 ∧
    s1TInt31.length = 54 ∧
    s1TInt38.length = 64 ∧
    checkStage1Grid 9 2520 2268 s1TInt31 = true ∧
    checkStage1Grid 10 27720 25200 s1TInt38 = true ∧
    ratLt (6, 7) (9, 10) = true ∧
    ratLt (7, 8) (9, 10) = true ∧
    ratLt (9, 10) (10, 11) = true := by
  decide

/-! ## 2. Stage 2 (D = 2): Binary-Ternary Decomposition Above 1/2 & Two-Sided Lifts -/

/-- Constructive Stage-2 Binary-Ternary range theorem above `1/2` (Theorem 3.1):
    scaling by `D > 0` (`U = U_n / D` with `4 * U_n < 3 * D`, `0 <= x_0, x_1, x_2 < U_n`,
    `0 <= tau_n`, `2 * tau_n <= D`), if `x_2 - 2*x_1 + x_0 = tau_n - D * b` for `b : Int`:
    - Case 1 (`2 * U_n - D <= tau_n`): forces `b = 0` or `b = 1`;
    - Case 2 (`0 <= tau_n <= 2 * U_n - D`): forces `b = -1` or `b = 0` or `b = 1`. -/
theorem stage2_bt_case_bounds (D Un tauN x0 x1 x2 b : Int)
    (hD : 0 < D) (hUhi : 4 * Un < 3 * D)
    (hx0 : 0 <= x0 ∧ x0 < Un) (hx1 : 0 <= x1 ∧ x1 < Un) (hx2 : 0 <= x2 ∧ x2 < Un)
    (ht0 : 0 <= tauN) (ht1 : 2 * tauN <= D)
    (heq : x2 - 2 * x1 + x0 = tauN - D * b) :
    (2 * Un - D <= tauN -> b = 0 ∨ b = 1) ∧
    (tauN <= 2 * Un - D -> b = -1 ∨ b = 0 ∨ b = 1) := by
  have hDb_hi : D * b < tauN + 2 * Un := by omega
  have hDb_lo : tauN - 2 * Un < D * b := by omega
  have hb_le1 : b <= 1 :=
    if h2 : 2 <= b then
      False.elim (by have := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 <= D); omega)
    else by omega
  have hb_ge_m1 : -1 <= b :=
    if hm2 : b <= -2 then
      False.elim (by have := Int.mul_le_mul_of_nonneg_left hm2 (by omega : 0 <= D); omega)
    else by omega
  refine ⟨?_, ?_⟩
  · intro hcase1
    have hb_ge0 : 0 <= b :=
      if hm1 : b <= -1 then
        False.elim (by have := Int.mul_le_mul_of_nonneg_left hm1 (by omega : 0 <= D); omega)
      else by omega
    exact if hb0 : b = 0 then Or.inl hb0 else Or.inr (by omega)
  · intro _
    exact if hbm : b = -1 then Or.inl hbm
          else if hb0 : b = 0 then Or.inr (Or.inl hb0)
          else Or.inr (Or.inr (by omega))

/-- Constructive two-sided unequal-interval strict dual bound (Theorem 3.2):
    if `L_i <= y_i < U_i` on every coordinate `0 <= i < k` and `sum_{w_i > 0} w_i > 0`,
    then `sum w_i y_i < sum_{w_i > 0} w_i U_i + sum_{w_i < 0} w_i L_i`. -/
theorem stage2_twosided_dual_strict_bound (k : Nat) (w y L U : Nat -> Int)
    (hlo : ∀ i, i < k -> L i <= y i)
    (hhi : ∀ i, i < k -> y i < U i)
    (hpos : 0 < intSum (fun i => if w i > 0 then w i else 0) k) :
    intSum (fun i => w i * y i) k <
    intSum (fun i => if w i > 0 then w i * U i else w i * L i) k := by
  have hle : ∀ n, n <= k ->
      intSum (fun i => w i * y i) n + intSum (fun i => if w i > 0 then w i else 0) n <=
      intSum (fun i => if w i > 0 then w i * U i else w i * L i) n := by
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
        have h1 : y m + 1 <= U m := by omega
        have h2 : w m * (y m + 1) <= w m * U m := Int.mul_le_mul_of_nonneg_left h1 (by omega)
        rw [Int.mul_add, Int.mul_one] at h2
        omega
      · simp only [hw, ite_false]
        have hneg : 0 <= -w m := by omega
        have h1 : (-w m) * L m <= (-w m) * y m := Int.mul_le_mul_of_nonneg_left hlom hneg
        rw [Int.neg_mul, Int.neg_mul] at h1
        omega
  have hfull := hle k (Nat.le_refl k)
  omega

def checkS2Orbit (o : List Int) (den uNum uDen : Int) : Bool :=
  let p := o.length
  let maxOk := allL (fun x => 0 <= x && x * uDen < uNum * den) o
  let d3Int := allL (fun i =>
    let v := nthInt o ((i + 3) % p) - 3 * nthInt o ((i + 2) % p) + 3 * nthInt o ((i + 1) % p) - nthInt o i
    v % den == 0) (rangeFrom 0 p)
  maxOk && d3Int

def checkS2Pairs (uMax : Int × Int) : List (Int × Int) -> List (Int × Int) -> Bool
  | [], [] => true
  | l :: ls, u :: us => ratLe (0, 1) l && ratLt l u && ratLe u uMax && checkS2Pairs uMax ls us
  | _, _ => false

def diffRatSum : List (Int × Int) -> List (Int × Int) -> Int × Int
  | [], [] => (0, 1)
  | l :: ls, u :: us => ratAdd (ratAdd u (-l.1, l.2)) (diffRatSum ls us)
  | _, _ => (0, 1)

def checkS2LiftTable (L U : List (Int × Int)) (uMax rho : Int × Int) : Bool :=
  let m := L.length
  m > 0 && U.length == m &&
  checkS2Pairs uMax L U &&
  ratEq (diffRatSum L U) ((m : Int) * rho.1, rho.2) &&
  ratLt (11, 24) rho

def fineWilfMax1 (p1 : Nat) : List Nat -> Nat
  | [] => 0
  | p2 :: rest =>
    let v := p1 + p2 - Nat.gcd p1 p2
    let r := fineWilfMax1 p1 rest
    if v > r then v else r

def fineWilfNeed (ps : List Nat) : Nat :=
  let rec go : List Nat -> Nat
    | [] => 0
    | p1 :: rest =>
      let v := fineWilfMax1 p1 ps
      let r := go rest
      if v > r then v else r
  go ps

/-- Exact kernel verification of all three Stage-2 Binary-Ternary trees (Fine-Wilf overlaps,
    `K_disj` thresholds `32, 44, 62`, all 6 classified `p_kill` orbits) and all 7 two-sided
    bucket tables (`613/1120` up to `4631/7800`) strictly beating Donahue's `11/24`. -/
theorem stage2_trees_fine_wilf_orbits_and_means :
    fineWilfNeed [1, 2, 3, 4, 5, 8] = 12 ∧ 12 <= 23 ∧
    fineWilfNeed [1, 2, 3, 4, 5, 7, 8] = 14 ∧ 14 <= 23 ∧
    fineWilfNeed [1, 2, 3, 4, 5, 6, 7, 8] = 14 ∧ 14 <= 27 ∧
    KDisj 2 [2, 3, 4, 5] = 32 ∧
    KDisj 2 [2, 3, 4, 5, 8] = 44 ∧
    KDisj 2 [2, 3, 4, 5, 7, 8] = 62 ∧
    checkS2Orbit [0, 1, 8, 5, 8, 1, 0, 5] 16 4 7 = true ∧
    checkS2Orbit [0, 1, 4, 9, 0, 9, 4, 1] 16 4 7 = true ∧
    checkS2Orbit [0, 2, 3, 3, 2, 0, 4] 7 7 12 = true ∧
    checkS2Orbit [0, 1, 4, 2, 2, 4, 1] 7 7 12 = true ∧
    checkS2Orbit [0, 0, 3, 2, 4, 2, 3] 7 7 12 = true ∧
    checkS2Orbit [0, 3, 4, 3, 0, 7] 12 8 13 = true ∧
    checkS2LiftTable [(0,1),(0,1),(0,1),(0,1)] [(4,7),(4,7),(4,7),(19,40)] (4,7) (613,1120) = true ∧
    checkS2LiftTable [(0,1),(0,1),(0,1),(0,1)] [(4,7),(4,7),(4,7),(87,175)] (4,7) (387,700) = true ∧
    checkS2LiftTable [(0,1),(0,1),(0,1),(0,1),(0,1),(7,500),(7,500)]
                     [(7,12),(7,12),(7,12),(7,12),(7,12),(427,750),(427,750)] (7,12) (863,1500) = true ∧
    checkS2LiftTable [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(11,500)]
                     [(7,12),(7,12),(7,12),(7,12),(7,12),(7,12),(421,750)] (7,12) (6059,10500) = true ∧
    checkS2LiftTable [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(2,125)]
                     [(7,12),(7,12),(7,12),(7,12),(7,12),(7,12),(851,1500)] (7,12) (6077,10500) = true ∧
    checkS2LiftTable [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(1,80)]
                     [(7,12),(7,12),(7,12),(7,12),(7,12),(7,12),(137,240)] (7,12) (487,840) = true ∧
    checkS2LiftTable [(0,1),(0,1),(13,400)] [(8,13),(8,13),(3031,5200)] (8,13) (4631,7800) = true := by
  decide

/-! ## 3. Stage 3 (D = 4): Exact Q_4 Binary Trees & K(4, {2, 3, 5}) = 58 -/

def q4Poly : List Int := polyMul (polyMul (phiPoly 2) (phiPoly 3)) (diffPoly 4)
def q23D5Poly : List Int := polyMul (polyMul (phiPoly 2) (phiPoly 3)) (diffPoly 5)

def circulantResidues (p : List Int) (per : Nat) : List Int :=
  mapL (fun r =>
    ((rangeFrom 0 p.length).filter (fun t => t % per == r)).foldl
      (fun acc t => acc + nthInt p t) 0) (rangeFrom 0 per)

def checkCircActionOnU5 (u : List Int) : Bool :=
  let c := circulantResidues q4Poly 5
  let vals := mapL (fun i =>
    (rangeFrom 0 5).foldl (fun acc j =>
      acc + nthInt c ((j + 5 - i) % 5) * nthInt u j) 0) (rangeFrom 0 5)
  let lo := vals.foldl (fun a b => if b < a then b else a) (nthInt vals 0)
  let hi := vals.foldl (fun a b => if b > a then b else a) (nthInt vals 0)
  hi - lo == 5 && allL (fun v => (v - lo) % 5 == 0) vals

/-- Exact kernel verification of `Q_4 = Phi_2 Phi_3 Delta^4`, `L(Q_4) = 4`,
    `K(4, {2, 3}) = 26 <= 33`, `K(4, {2, 3, 5}) = 58`, the `Q_4` period-5 circulant
    `[1, -4, 1, 1, 1]`, and binary span-`1/5` action on all 3 orbits of `p = 5`. -/
theorem stage3_q4_norm_thresholds_and_u5_orbits :
    q4Poly = [1, -2, 0, 1, 1, 0, -2, 1] ∧
    polyHalfL1Ok q4Poly 4 = true ∧
    KMixedSimple 4 [2, 3] = 26 ∧
    KMixedSimple 4 [2, 3, 5] = 58 ∧
    circulantResidues q4Poly 5 = [1, -4, 1, 1, 1] ∧
    checkCircActionOnU5 [0, 0, 0, 0, 1] = true ∧
    checkCircActionOnU5 [0, 0, 0, 1, 1] = true ∧
    checkCircActionOnU5 [0, 0, 1, 0, 1] = true := by
  decide

def s3Q4Tree15 : List (List Int × List Int) := [
  ([0, 0, 0, 0, 0, 0, 0, 1], [-1, -2, -3, -4, -4, -3, -3]),
  ([0, 0, 0, 0, 0, 0, 1], [0, -1, -2, -3, -4, -4]),
  ([0, 0, 0, 0, 0, 1], [0, -1, -2, -3, -4]),
  ([0, 0, 0, 0, 1], [-171, -229, -343, -400]),
  ([0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 4, 3, 2, 1]),
  ([0, 0, 0, 1, 0, 0, 0, 1], [-2, -2, -4, -4, -4, -3, -3]),
  ([0, 0, 0, 1, 0, 0, 1], [0, -1, -2, -1, -1, -1]),
  ([0, 0, 0, 1, 0, 1], [-1, -1, -2, -1, -1]),
  ([0, 0, 0, 1, 1], [-10, -11, -12, -4]),
  ([0, 0, 1, 0, 0, 0, 0], [3, 10, 34, 34, 24, 19]),
  ([0, 0, 1, 0, 0, 0, 1], [0, -1, 0, -1, -1, -1]),
  ([0, 0, 1, 0, 0, 1], [-1, -2, 1, -1, -2]),
  ([0, 0, 1, 0, 1], [-1, -2, 0, -4]),
  ([0, 0, 1, 1, 0, 0, 0], [1, 3, 8, 8, 5, 3]),
  ([0, 0, 1, 1, 0, 0, 1], [-1, -3, -2, -1, -1, -2]),
  ([0, 0, 1, 1, 0, 1], [-1, -2, -2, -1, -1]),
  ([0, 0, 1, 1, 1], [-1, -2, -2, -1]),
  ([0, 1, 0, 0, 0, 0], [0, 4, 3, 2, 1]),
  ([0, 1, 0, 0, 0, 1], [-1, 0, -1, -1, -1]),
  ([0, 1, 0, 0, 1], [-1, 1, 0, -1]),
  ([0, 1, 0, 1, 0, 0], [0, 4, 0, 2, 1]),
  ([0, 1, 0, 1, 0, 1], [-1, -1, -2, -1, -1]),
  ([0, 1, 0, 1, 1], [-3, -1, -2, -1]),
  ([0, 1, 1, 0, 0, 0], [2, 6, 6, 4, 3]),
  ([0, 1, 1, 0, 0, 1], [-2, -1, 0, -1, -2]),
  ([0, 1, 1, 0, 1], [-1, 0, 1, -1]),
  ([0, 1, 1, 1, 0, 0], [0, 1, 2, 2, 1]),
  ([0, 1, 1, 1, 0, 1], [-1, -1, -1, 0, -1]),
  ([0, 1, 1, 1, 1], [-4, -3, -2, -1])
]

def lookupQ4 (pref : List Int) : List (List Int × List Int) -> Option (List Int)
  | [] => none
  | (k, v) :: rest => if k == pref then some v else lookupQ4 pref rest

def checkQ4Dual15 (pref ht : List Int) : Bool :=
  if ht.length + 1 != pref.length then false
  else
    let h := polyMul ht [-1, 1]
    let w := polyMul ht q23D5Poly
    let wPos := polyPosSum w
    let hb := dotInt h pref
    polySum w == 0 && wPos > 0 && (-5) * hb >= wPos

def dfsQ4Tree15 : Nat -> List Int -> Bool × Nat × List (List Int)
  | 0, pref =>
    match lookupQ4 pref s3Q4Tree15 with
    | some ht => (checkQ4Dual15 pref ht, 1, [])
    | none => (true, 0, [pref])
  | fuel + 1, pref =>
    match lookupQ4 pref s3Q4Tree15 with
    | some ht => (checkQ4Dual15 pref ht, 1, [])
    | none =>
      let (ok0, p0, l0) := dfsQ4Tree15 fuel (appendL pref [0])
      let (ok1, p1, l1) := dfsQ4Tree15 fuel (appendL pref [1])
      (ok0 && ok1, p0 + p1, appendL l0 l1)

/-- Full kernel DFS verification of the entire 29-node `Q_4` binary tree on `[0, 1/5)`
    (`L_win = 8, k >= 15`): all 29 pruned nodes satisfy `-5 * (h . b) >= W_+ > 0` and
    the unique surviving leaf is `(0, 0, 0, 0, 0, 0, 0, 0)`. -/
theorem stage3_q4_tree_1_5_full_dfs :
    let res := dfsQ4Tree15 7 [0]
    s3Q4Tree15.length = 29 ∧
    res.1 = true ∧
    res.2.1 = 29 ∧
    res.2.2 = [[0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide

/-! ## 4. Stage 4 (D = 8): Repeated-Root Peeling, Parity-Shift q = 4, Exact 1/25, & m = 27 Howell -/

/-- Constructive Lemma 5.1 scale-invariant `q = 2` peeling contradiction:
    if `|sum w_i x_i| < L * U` (cleared by denominator `Ud > 0`: `Ud * |c * hVal| < L * Un`),
    `|c| >= 1`, and `L * Un <= Ud * |hVal|`, then `False`. -/
theorem stage4_lemma41_scale_invariant_q2 (L Un Ud c hVal : Int)
    (hUd : 0 < Ud)
    (hc : 1 <= intAbs c)
    (hcap : L * Un <= Ud * intAbs hVal)
    (hstrict : Ud * (intAbs c * intAbs hVal) < L * Un) :
    False := by
  have h1 : intAbs hVal <= intAbs c * intAbs hVal := by
    have hnn : 0 <= intAbs hVal := by unfold intAbs; split <;> omega
    have hm := Int.mul_le_mul_of_nonneg_right hc hnn
    rw [Int.one_mul] at hm
    exact hm
  have h2 : Ud * intAbs hVal <= Ud * (intAbs c * intAbs hVal) :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  omega

/-- Constructive Theorem 5.3 Parity-Shift Orbit-2 algebraic classification:
    for any 4-periodic `b = (b0, b1, b2, b3)` solving `(E + 1) b = (1, 0, -1, 0)`,
    we have `b = (b0, 1 - b0, b0 - 1, -b0)`, `b3 + b0 = 0`,
    `(E^2 + 1) b = (2*b0 - 1) * (1, -1, 1, -1)`, and whenever `b0 != 0` and `b0 != 1`,
    `|2*b0 - 1| >= 3` (so `181/4` divides down to `181/12 <= 25`). -/
theorem stage4_parity_shift_orbit2_algebra (b0 b1 b2 b3 : Int)
    (h01 : b0 + b1 = 1) (h12 : b1 + b2 = 0) (h23 : b2 + b3 = -1) :
    b1 = 1 - b0 ∧
    b2 = b0 - 1 ∧
    b3 = -b0 ∧
    b3 + b0 = 0 ∧
    b0 + b2 = 2 * b0 - 1 ∧
    b1 + b3 = -(2 * b0 - 1) ∧
    (b0 ≠ 0 -> b0 ≠ 1 -> 3 <= intAbs (2 * b0 - 1)) ∧
    181 <= 12 * 25 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
  intro hne0 hne1
  unfold intAbs
  split <;> omega

def checkPeelStep (D : Nat) (Rfs : List Nat) (qPeel : Nat) (Hfs : List Nat)
    (Lcap kCap : Nat) (expectedL : Int) : Bool :=
  let H := Hfs.foldl (fun acc q => polyMul acc (phiPoly q)) [1]
  let W := polyMul H (buildCycPoly D Rfs)
  let deg := W.length - 1
  let coprimeOk := allL (fun q => q != qPeel) Hfs
  coprimeOk && polyHalfL1Ok W expectedL && expectedL <= (Lcap : Int) && deg + phiDeg qPeel <= kCap

/-- Exact kernel verification of Stage-4 Regime I: `P_0` (`deg = 27 < 33, L = 18`), all 5
    repeated-root peels (`L = 34, 34, 38, 34, 39 <= 40`), slicer `Q_sl3 = Phi_2^3 Delta^9`
    (`L = 84`, circulant `[0, 81, -81]`), `K_disj(8, {2, 3}) = 44`, `K_disj(8, {2}) = 26`,
    and exact means `7421/583200`, `37249/2916000`, `13/800` strictly beating `1/81`. -/
theorem stage4_regime1_peels_slicer_and_means :
    let P0 := buildCycPoly 8 [2, 2, 3, 3, 4, 5, 7]
    let Qsl3 := buildCycPoly 8 [2, 2, 2]
    P0.length - 1 = 27 ∧
    polyHalfL1Ok P0 18 = true ∧
    checkPeelStep 8 [2, 2, 3, 3, 4, 5] 7 [] 40 33 34 = true ∧
    checkPeelStep 8 [2, 2, 3, 3, 5] 4 [] 40 33 34 = true ∧
    checkPeelStep 8 [2, 2, 3, 3] 5 [] 40 33 38 = true ∧
    checkPeelStep 8 [2, 2, 3] 3 [5, 7] 40 33 34 = true ∧
    checkPeelStep 8 [2, 3] 2 [3, 5, 7] 40 33 39 = true ∧
    polyHalfL1Ok Qsl3 84 = true ∧
    84 * 13 < 2 * 800 ∧
    circulantResidues Qsl3 3 = [0, 81, -81] ∧
    KDisj 8 [2, 3] = 44 ∧
    KDisj 8 [2] = 26 ∧
    ratEq (ratAdd (1, 1) (ratAdd (3 * 253, 27 * 800) (-24, 27 * 200))) (81 * 7421, 583200) = true ∧
    ratEq (ratAdd (1, 1) (ratAdd (3 * 253, 27 * 800) (-24, 27 * 2000))) (81 * 37249, 2916000) = true ∧
    ratLt (1, 81) (7421, 583200) = true ∧
    ratLt (7421, 583200) (37249, 2916000) = true ∧
    ratLt (37249, 2916000) (13, 800) = true := by
  decide

def s4MixedDuals : List (Int × Int × Nat × List Int) := [
  (1, 1, 0, [0, 0, 0, -29575, -207870, -806144, -2256238, -5019659, -9203190, -14270486, -19049562, -22086600, -22246988, -19314985, -14193917, -8560089, -4074926, -1511128, -399951, -58012, 0, 0, 0, 0]),
  (1, 1, 1, [0, -21398, -152741, -604330, -1737758, -4017977, -7817089, -13097907, -19104262, -24283889, -26768647, -25835694, -22047452, -16736314, -11329653, -6840288, -3677110, -1760208, -754375, -290144, -96715, -26377, -5275, -586]),
  (1, 1, 2, [0, 0, 0, 0, 0, -29575, -207870, -806144, -2256238, -5019659, -9203190, -14270486, -19049562, -22086600, -22246988, -19314985, -14193917, -8560089, -4074926, -1511128, -399951, -58012, 0, 0]),
  (1, -1, 0, [1423, 12805, 64025, 234759, 704276, 1775671, 3846507, 7316729, 12443606, 19172341, 26989859, 34868197, 41382782, 45022600, 44640958, 39927232, 31711711, 21847339, 12622558, 5869839, 2144897, 561965, 80911, 0]),
  (1, -1, 1, [0, 0, 0, 0, 29575, 207870, 806144, 2256238, 5019659, 9203190, 14270486, 19049562, 22086600, 22246988, 19314985, 14193917, 8560089, 4074926, 1511128, 399951, 58012, 0, 0, 0]),
  (1, -1, 2, [0, -635855, -3656530, -11783691, -27829919, -53287250, -86933087, -124335936, -158646252, -182560566, -190849904, -182346371, -159784645, -128463157, -94492407, -63200586, -38069301, -20374939, -9513842, -3792176, -1264059, -344743, -68949, -7661]),
  (-1, 1, 0, [-1423, -12805, -64025, -234759, -704276, -1775671, -3846507, -7316729, -12443606, -19172341, -26989859, -34868197, -41382782, -45022600, -44640958, -39927232, -31711711, -21847339, -12622558, -5869839, -2144897, -561965, -80911, 0]),
  (-1, 1, 1, [0, 0, 0, 0, -29575, -207870, -806144, -2256238, -5019659, -9203190, -14270486, -19049562, -22086600, -22246988, -19314985, -14193917, -8560089, -4074926, -1511128, -399951, -58012, 0, 0, 0]),
  (-1, 1, 2, [0, 635855, 3656530, 11783691, 27829919, 53287250, 86933087, 124335936, 158646252, 182560566, 190849904, 182346371, 159784645, 128463157, 94492407, 63200586, 38069301, 20374939, 9513842, 3792176, 1264059, 344743, 68949, 7661]),
  (-1, -1, 0, [0, 0, 0, 29575, 207870, 806144, 2256238, 5019659, 9203190, 14270486, 19049562, 22086600, 22246988, 19314985, 14193917, 8560089, 4074926, 1511128, 399951, 58012, 0, 0, 0, 0]),
  (-1, -1, 1, [0, 20358, 145227, 574162, 1649338, 3808213, 7393791, 12350562, 17930043, 22625721, 24653086, 23386317, 19465707, 14256350, 9162418, 5125332, 2457942, 990776, 330259, 90071, 18014, 2002, 0, 0]),
  (-1, -1, 2, [0, 0, 0, 0, 0, 29575, 207870, 806144, 2256238, 5019659, 9203190, 14270486, 19049562, 22086600, 22246988, 19314985, 14193917, 8560089, 4074926, 1511128, 399951, 58012, 0, 0])
]

def checkS4MixedEntry (entry : Int × Int × Nat × List Int) : Bool :=
  let (s2, s3, r3, h) := entry
  let w := polyMul h (diffPoly 9)
  let L := polyPosSum w
  let d2Num := (rangeFrom 0 33).foldl (fun acc i => acc + nthInt w i * (s2 * ((i % 2 : Nat) : Int))) 0
  let d3Num := (rangeFrom 0 33).foldl (fun acc i => acc + nthInt w i * (if i % 3 == r3 then s3 else 0)) 0
  w.length == 33 && polySum w == 0 && L > 0 && d2Num >= 0 && d3Num >= 0 &&
  800 * (81 * d2Num + 256 * d3Num) >= 13 * 256 * 81 * L

/-- Exact kernel verification of all 12 monotone mixed-`(u_2 + u_3)` duals at `k = 33, U_max = 13/800`. -/
theorem stage4_regime1_12_mixed_duals_certified :
    s4MixedDuals.length = 12 ∧
    allL checkS4MixedEntry s4MixedDuals = true := by
  decide

def checkL1Dual (Q h targ : List Int) (k : Nat) (capNum capDen : Int) : Bool :=
  let w := polyMul h Q
  let L := polyPosSum w
  let dot := intAbs (dotInt h targ)
  w.length == k && polySum w == 0 && dot > 0 && L * capDen <= capNum * dot

def periodicTarget (pat : List Int) (sh len : Nat) : List Int :=
  let p := pat.length
  mapL (fun j => nthInt pat ((j + sh) % p)) (rangeFrom 0 len)

def s4P4Orb1Duals : List (List Int) := [
  [0, 0, 0, 3, 10, 20, 35, 56, 76, 99, 118, 130, 142, 144, 138, 131, 115, 95, 74, 51, 34, 20, 9, 4, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, -1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -3, -10, -20, -35, -56, -76, -99, -118, -130, -142, -144, -138, -131, -115, -95, -74, -51, -34, -20, -9, -4, -1, 0, 0],
  [0, 0, 0, 0, 1, 3, 5, 7, 10, 14, 16, 17, 18, 19, 19, 16, 14, 12, 9, 6, 3, 2, 1, 0, 0, 0, 0]
]
def s4P4Orb2sDuals : List (List Int) := [
  [-2, -10, -31, -47, -67, -94, -118, -134, -146, -136, -120, -101, -70, -29, 9, 50, 81, 100, 116, 128, 119, 106, 86, 62, 45, 30, 9, 2],
  [-3, -13, -19, -27, -41, -55, -67, -80, -86, -93, -103, -108, -107, -108, -105, -103, -101, -94, -83, -78, -69, -60, -50, -37, -25, -20, -11, -4],
  [0, 3, 8, 13, 14, 19, 22, 23, 20, 16, 9, 6, 0, -7, -13, -16, -18, -16, -16, -16, -13, -6, -4, -1, -1, -1, 1, 3],
  [4, 11, 20, 25, 37, 50, 60, 69, 78, 83, 94, 101, 103, 105, 108, 107, 108, 103, 93, 86, 80, 67, 55, 41, 27, 19, 13, 3]
]
def s4HP4Large : List Int := [2, 4, 7, 9, 11, 14, 16, 16, 16, 14, 13, 10, 7, 3, 0, -3, -6, -8, -9, -10, -9, -8, -6, -5, -4, -2]
def s4P5Duals : List (List Int × Nat × List Int) := [
  ([-1, -1, 0, 1, 1], 0, [0, 0, -1, -4, -10, -22, -39, -63, -94, -137, -190, -255, -332, -419, -506, -592, -659, -699, -708, -682, -618, -533, -431, -324, -228, -149, -85, -43, -17, -3, 0]),
  ([-1, -1, 0, 1, 1], 1, [0, -1, -5, -15, -34, -68, -119, -193, -289, -407, -541, -682, -820, -941, -1034, -1088, -1096, -1058, -979, -866, -728, -581, -434, -301, -192, -108, -52, -20, -4, 0, 0]),
  ([-1, -1, 0, 1, 1], 2, [0, -2, -5, -13, -25, -44, -70, -106, -149, -197, -247, -296, -336, -365, -377, -371, -347, -307, -254, -196, -138, -85, -42, -12, 9, 19, 19, 15, 8, 2, 0]),
  ([-1, -1, 0, 1, 1], 3, [0, 0, 0, 0, 0, -1, -3, -7, -13, -22, -33, -43, -52, -54, -47, -31, -6, 25, 60, 94, 123, 141, 148, 141, 122, 93, 62, 32, 12, 2, 0]),
  ([-1, -1, 0, 1, 1], 4, [0, 0, 0, -2, -9, -26, -58, -110, -186, -286, -410, -553, -709, -867, -1018, -1144, -1237, -1283, -1278, -1220, -1119, -981, -822, -655, -493, -347, -226, -130, -64, -25, -5]),
  ([-1, -1, 1, 0, 1], 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, -4, -6, -7, -8, -10, -10, -8, -7, -6, -4, -3, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([-1, -1, 1, 0, 1], 1, [0, 0, -2, -5, -11, -16, -21, -24, -24, -22, -17, -9, -3, 1, 2, -2, -11, -22, -34, -45, -50, -49, -46, -38, -29, -20, -10, -4, -1, 0, 0]),
  ([-1, -1, 1, 0, 1], 2, [0, -2, -6, -12, -16, -20, -21, -17, -8, 4, 20, 36, 47, 54, 54, 46, 33, 17, 0, -11, -17, -20, -18, -14, -9, -3, 1, 2, 1, 0, 0]),
  ([-1, -1, 1, 0, 1], 3, [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  ([-1, -1, 1, 0, 1], 4, [0, 0, 0, 0, -1, -3, -6, -10, -12, -14, -12, -8, -2, 6, 13, 16, 16, 11, 0, -13, -26, -39, -45, -45, -43, -36, -28, -19, -10, -4, -1]),
  ([-1, 0, 0, 0, 1], 0, [0, 0, -16673261797962, -72601989727080, -197420943072504, -439635321141804, -830706087774996, -1403141679191496, -2167544825987334, -3104685125970408, -4155093511710678, -5251808735555568, -6292333851868113, -7162393156216077, -7773616991287863, -8050230836313483, -7933555372579575, -7448257543348525, -6647694901953890, -5611565972066792, -4481992209914537, -3368704014798743, -2364738302823995, -1542317010486987, -926403956742838, -507194504589808, -246335834763130, -102913315144864, -35293518547525, -7058703709505, 0]),
  ([-1, 0, 0, 0, 1], 1, [9787135766552480, 31719286248850389, 80299345111832105, 167316707101462373, 296775890176565723, 476805603262102252, 706522183340065292, 965720222819433663, 1242490226463737381, 1514277455565253006, 1752714546334424666, 1939175187213614199, 2057414548743174949, 2090765123302745252, 2040018794246994612, 1909863880916488819, 1709842763993898329, 1461771175035162531, 1188376613715419451, 911806333793570016, 655994802956364508, 437871813712856777, 265837972712059317, 144028398733430763, 65513862801820373, 24271595111711705, 5315922809011269, 0, 0, 0, 0]),
  ([-1, 0, 0, 0, 1], 2, [-6929522090073, -34647610450365, -101917339424806, -236098667424926, -462167930987204, -808606937112740, -1287923629025801, -1904737416949349, -2640692320735299, -3461958056607205, -4316268960616177, -5139138769301915, -5857008173319330, -6405250613939700, -6723133037579860, -6774358889302268, -6552263408136365, -6075005021090091, -5388504692235946, -4560051075091384, -3670657486846525, -2791353663899701, -1994069737052074, -1321850529439694, -799302709295040, -431185024068672, -200340815689965, -72463699292115, -21312852732975, -4262570546595, 0]),
  ([-1, 0, 0, 0, 1], 3, [107898411986540, 539492059932700, 1834273003771180, 5071225363367380, 11506512031258648, 23005068320600440, 41423873802631356, 67887325732151636, 103351926518104484, 146797204118885604, 195805085468662441, 246538024859295757, 294152902471034577, 333604918432733807, 360334256526882713, 371463655033095453, 366001680668219464, 344438795336233564, 310081240687725498, 266494733206006358, 218183247321728612, 169540428498818472, 124527694703105527, 85557124236481051, 54572009355358369, 31720926020990599, 16473965228806411, 7234162602923831, 2554401973357260, 528899188408668, 0]),
  ([-1, 0, 0, 0, 1], 4, [2191321612154850, 10956608060774250, 37252467406632450, 94343492889619707, 204376227765206835, 389847205989748119, 671644957742248779, 1068990351775104711, 1581776268954125625, 2191057062545815929, 2851162462421224281, 3507214481874796981, 4091892465961114505, 4528498309163901851, 4772499677722762025, 4797820548819360161, 4594727772885752111, 4203122665426930914, 3667248017175723562, 3042343272657972181, 2393596420575266153, 1779439964175687333, 1235907594085324101, 796728794182126142, 469167599137086004, 246873106126824226, 110091572098262276, 40150230778779855, 8808545932875843, 0, 0]),
  ([-1, 0, 0, 1, 0], 0, [0, 0, -369802918666566, -1849014593332830, -5428078382985286, -11972390134209734, -23516512756127537, -40795263683594837, -64829536437313595, -96168257159542541, -134190099456343989, -176189049066311221, -221734763729152210, -265675091340166614, -304942125952950485, -336353286332766677, -356585472501875901, -361416067846864003, -353285658288685840, -329350421408226972, -292529083443403193, -247093851557618075, -197222131183967882, -145275988686217178, -100892479217345525, -62621221348863067, -33915825880915671, -15470126649751851, -5429350920980448, 0, 0]),
  ([-1, 0, 0, 1, 0], 1, [0, -40289265463680, -136129628442404, -358334018502580, -783211595901028, -1482802150224028, -2529824720504023, -4018435657961395, -5926140604454637, -8244559529104799, -10886072562382109, -13659145147149349, -16338932693054838, -18741839040209658, -20531085158035301, -21549467541134629, -21681466851721045, -20851663555443531, -19142094781847198, -16767191783498936, -13899017094980690, -10857173744655548, -7942075979759951, -5337637084052569, -3230765253235242, -1716271970270526, -745574657114718, -219286663857270, -43857332771454, 0, 0]),
  ([-1, 0, 0, 1, 0], 2, [-2367759021255, -11838795106275, -40251903361335, -88063838790183, -175897209379077, -307569841764201, -489116656005390, -722222946129798, -1010720236594311, -1324232008164081, -1665477384127443, -1999321186177403, -2299840904650126, -2539953878826898, -2708631320532361, -2759204996940469, -2713740048303694, -2555596827267240, -2298211812625193, -1960765292267921, -1591383877689120, -1182310256274826, -808216940039989, -475329442702737, -210394412171357, -26284812236147, 49493796011657, 78025994537109, 36574551824640, 7314910364928, 0]),
  ([-1, 0, 0, 1, 0], 3, [0, 0, 25201513566, 126007567830, 428425730622, 1184471137602, 2847771032958, 8912336104826, 20618208400807, 42578600971675, 77591519724025, 128462941061773, 193535450690473, 272921355100077, 356958834838676, 438077075865596, 503509025650815, 543801869744401, 551619519745219, 526916484423827, 471646242734730, 394042681550886, 306837710899610, 219269249311198, 141863296351171, 81357130606107, 39467648342984, 14396032219448, 3979083870058, 0, 0]),
  ([-1, 0, 0, 1, 0], 4, [0, 297273385279104, 899424176154879, 2118933798541563, 4337715169387166, 7725047352029500, 12368125089896689, 18692987133218683, 26200232970269254, 34617942050604328, 43552955799248985, 52034842254734099, 59126239203985343, 64489800097300375, 67036535591204751, 66573735190712325, 63444780839029028, 57756864343354798, 50084766074363560, 41553379591166364, 32620336063770308, 24100327772716886, 16743985894608134, 10734944046567356, 6166459722932162, 3171021749094454, 1341717096451950, 381321399400326, 70611237568710, 0, 0]),
  ([-1, 0, 1, -1, 1], 0, [0, 0, -552644475586, -2763222377930, -7600109757437, -17000058714917, -31936438173293, -53506888163375, -81417292170387, -115051796754343, -152448005420473, -191062631442095, -227399311983354, -258743797639320, -281212989120070, -292782460964840, -292229037867830, -279274589316576, -254906341744720, -222307674740632, -183832434070372, -143368324370218, -104834367251500, -70705483813322, -42840091471338, -23233434067998, -10408211128350, -3365047938294, -802128570390, 0, 0]),
  ([-1, 0, 1, -1, 1], 1, [0, 0, 1223702483581095, 6118512417905475, 15249577658121795, 33305190193757145, 61612511948232420, 101094958863401430, 152121547977992815, 214318959298867745, 281201031904655540, 351221188606715354, 417036123500822675, 471745063318614143, 509847080549479173, 528472581379630807, 520480664439493600, 490416018571723598, 439503064575521112, 373274629013402952, 300869801312932030, 229706214341145236, 163712527670235290, 110124996399295050, 67641504670329760, 37657878140585500, 18522897030958960, 7816369692762940, 2705125188533650, 541025037706730, 0]),
  ([-1, 0, 1, -1, 1], 2, [0, 19070818359264, 95354091796320, 324203912107488, 896328462885408, 1851184312146253, 3492669387154049, 5914982378034365, 9188230725803267, 13335574539742013, 18365032872067697, 23806515872529635, 29608058453883491, 35206351187397668, 40112245130953446, 43872420271010434, 46215099247272292, 46443937161295618, 44840992704657574, 41261104298399038, 35933067750772018, 29461334438011144, 22690987686102958, 15857577424857140, 10232518207749504, 5983979763986304, 2943386394285840, 1184756386499472, 372549442276440, 0, 0]),
  ([-1, 0, 1, -1, 1], 3, [0, 0, -430183251414, -2150916257070, -7313115274038, -17441742223313, -34726354444057, -61562076379201, -98007141149053, -142781338012819, -193638505494049, -243212575844298, -288034356661430, -319689310424177, -333522058487791, -326564569571541, -300108702536757, -253101550370024, -195774032566678, -131950512495532, -70083498588852, -17394882852695, 18969329770009, 41962789884210, 44717361401450, 32751176172290, 20851688033540, 8540185392200, 2511819233000, 502363846600, 0]),
  ([-1, 0, 1, -1, 1], 4, [811913623000, 4059568115000, 13802531591000, 34787227019189, 74882673089945, 141582712184213, 240943979210883, 378219208557589, 551631238992697, 756170927689284, 983967121188200, 1217820497392433, 1440546244427385, 1635883725600319, 1781620699856029, 1863598765282890, 1876138981156850, 1812189436493237, 1674636808370711, 1482660035303321, 1245211671144545, 985026777081352, 730882170674388, 498781908575145, 302308123614165, 164135317578939, 72231671252205, 21244609191825, 4248921838365, 0, 0])
]
def s4HP2 : List Int := [16, 58, 139, 271, 460, 698, 980, 1282, 1581, 1850, 2066, 2201, 2244, 2184, 2021, 1766, 1439, 1058, 660, 269, -87, -382, -599, -736, -786, -764, -685, -567, -431, -302, -187, -101, -44, -13]

def isShiftOrNeg4 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) : Bool :=
  (a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3) ||
  (a1 == b0 && a2 == b1 && a3 == b2 && a0 == b3) ||
  (a2 == b0 && a3 == b1 && a0 == b2 && a1 == b3) ||
  (a3 == b0 && a0 == b1 && a1 == b2 && a2 == b3) ||
  (-a0 == b0 && -a1 == b1 && -a2 == b2 && -a3 == b3) ||
  (-a1 == b0 && -a2 == b1 && -a3 == b2 && -a0 == b3) ||
  (-a2 == b0 && -a3 == b1 && -a0 == b2 && -a1 == b3) ||
  (-a3 == b0 && -a0 == b1 && -a1 == b2 && -a2 == b3)

def kerPhi4ExhaustiveOk : Bool :=
  allL (fun a0 => allL (fun a1 =>
    let a2 := -a0
    let a3 := -a1
    if a0 != 0 || a1 != 0 then
      isShiftOrNeg4 a0 a1 a2 a3 1 1 (-1) (-1) ||
      isShiftOrNeg4 a0 a1 a2 a3 1 0 (-1) 0
    else true) [-1, 0, 1]) [-1, 0, 1]

def isShiftOrNeg5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Int) : Bool :=
  (a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4) ||
  (a1 == b0 && a2 == b1 && a3 == b2 && a4 == b3 && a0 == b4) ||
  (a2 == b0 && a3 == b1 && a4 == b2 && a0 == b3 && a1 == b4) ||
  (a3 == b0 && a4 == b1 && a0 == b2 && a1 == b3 && a2 == b4) ||
  (a4 == b0 && a0 == b1 && a1 == b2 && a2 == b3 && a3 == b4) ||
  (-a0 == b0 && -a1 == b1 && -a2 == b2 && -a3 == b3 && -a4 == b4) ||
  (-a1 == b0 && -a2 == b1 && -a3 == b2 && -a4 == b3 && -a0 == b4) ||
  (-a2 == b0 && -a3 == b1 && -a4 == b2 && -a0 == b3 && -a1 == b4) ||
  (-a3 == b0 && -a4 == b1 && -a0 == b2 && -a1 == b3 && -a2 == b4) ||
  (-a4 == b0 && -a0 == b1 && -a1 == b2 && -a2 == b3 && -a3 == b4)

def kerPhi5ExhaustiveOk : Bool :=
  allL (fun a0 => allL (fun a1 => allL (fun a2 => allL (fun a3 =>
    let a4 := -(a0 + a1 + a2 + a3)
    if (-1 <= a4 && a4 <= 1) && (a0 != 0 || a1 != 0 || a2 != 0 || a3 != 0 || a4 != 0) then
      isShiftOrNeg5 a0 a1 a2 a3 a4 (-1) (-1) 0 1 1 ||
      isShiftOrNeg5 a0 a1 a2 a3 a4 (-1) (-1) 1 0 1 ||
      isShiftOrNeg5 a0 a1 a2 a3 a4 (-1) 0 0 0 1 ||
      isShiftOrNeg5 a0 a1 a2 a3 a4 (-1) 0 0 1 0 ||
      isShiftOrNeg5 a0 a1 a2 a3 a4 (-1) 0 1 (-1) 1
    else true) [-1, 0, 1]) [-1, 0, 1]) [-1, 0, 1]) [-1, 0, 1]

def s4R4Poly : List Int := [-1, 4, -4, -2, 2, 5, -1, -8, 5, 2, -2, -5, 8, 1, -5, -2, 2, 4, -4, 1]
def s4RbPoly : List Int := [-1, 5, -9, 7, -5, 10, -11, 3, 2, 0, -2, -3, 11, -10, 5, -7, 9, -5, 1]
def s4R4bPoly : List Int := [-1, 5, -10, 12, -14, 17, -16, 13, -9, 3, 0, -3, 9, -13, 16, -17, 14, -12, 10, -5, 1]
def s4Qsl5Poly : List Int := [-1, 5, -8, 2, 4, 2, -1, -15, 15, 1, -2, -4, -2, 8, -5, 1]
def s4R23Poly : List Int := [-1, 7, -20, 29, -21, 6, 0, -6, 21, -29, 20, -7, 1]

/-- Complete kernel verification of Stage-4 Regime II Parity-Shift `q = 4`, `q = 7`, `q = 3`,
    and `q = 2` peels plus `K(8, {2, 3}) = 46`:
    - exact literal-polynomial identity checks against `buildCycPoly`;
    - `q = 7` peel (`H = Phi_2`, `L = 21 <= 25`);
    - Parity-Shift `q = 4` peel: `L(R4) = 34 < 50`, exhaustive `ker(Phi_4) cap {-1,0,1}^4`
      classification (2 orbits), all 4 Orbit-1 duals (`<= 25`), all 4 Orbit-2 small duals
      (`<= 25`), and `h_p4_large` (`L = 181, |H(-1)| = 4`, so `181/4` and `181/12 <= 25`);
    - `q = 3` peel (`H = Phi_2 Phi_4 Phi_5 Phi_7`, `L = 22 <= 25`) and scale-invariant `q = 2`
      peel `h_p2` (`L = 354, |H(-1)| = 15`, `118/5 <= 25`). -/
theorem stage4_regime2_parity_shift_and_peels :
    s4R4Poly = buildCycPoly 8 [2, 2, 3, 3, 5] ∧
    s4RbPoly = buildCycPoly 8 [2, 3, 3, 5] ∧
    s4R4bPoly = buildCycPoly 8 [2, 3, 3, 4, 5] ∧
    s4Qsl5Poly = buildCycPoly 8 [2, 2, 3, 3] ∧
    s4R23Poly = buildCycPoly 8 [2, 3] ∧
    KMixedSimple 8 [2, 3] = 46 ∧
    checkPeelStep 8 [2, 2, 3, 3, 4, 5] 7 [2] 25 46 21 = true ∧
    polyHalfL1Ok s4R4Poly 34 = true ∧ 34 < 50 ∧
    kerPhi4ExhaustiveOk = true ∧
    allL (fun sh =>
      let h := match s4P4Orb1Duals.drop sh with | x :: _ => x | [] => []
      checkL1Dual s4R4Poly h (periodicTarget [1, 1, -1, -1] sh 27) 46 25 1) [0, 1, 2, 3] = true ∧
    allL (fun sh =>
      let h := match s4P4Orb2sDuals.drop sh with | x :: _ => x | [] => []
      checkL1Dual s4RbPoly h (periodicTarget [0, 1, -1, 0] sh 28) 46 25 1) [0, 1, 2, 3] = true ∧
    polyPosSum (polyMul s4HP4Large s4R4bPoly) = 181 ∧
    intAbs (dotInt s4HP4Large (periodicTarget [1, -1] 0 26)) = 4 ∧
    checkL1Dual s4R4bPoly s4HP4Large (periodicTarget [1, -1] 0 26) 46 75 1 = true ∧
    checkPeelStep 8 [2, 2, 3] 3 [2, 4, 5, 7] 25 46 22 = true ∧
    polyPosSum (polyMul s4HP2 s4R23Poly) = 354 ∧
    intAbs (dotInt s4HP2 (periodicTarget [1, -1] 0 34)) = 15 ∧
    checkL1Dual s4R23Poly s4HP2 (periodicTarget [1, -1] 0 34) 46 25 1 = true := by
  decide

/-- Complete kernel verification of the Stage-4 Regime II `Phi_5` peel at exact cap `25/1`:
    `L(Q_sl5) = 38 < 50`, exhaustive `ker(Phi_5) cap {-1,0,1}^5` classification (5 canonical
    orbits), and all 25 shifts refuted at exact cap `25/1`. -/
theorem stage4_regime2_phi5_all_25_shifts :
    polyHalfL1Ok s4Qsl5Poly 38 = true ∧ 38 < 50 ∧
    kerPhi5ExhaustiveOk = true ∧
    s4P5Duals.length = 25 ∧
    allL (fun (aCan, sh, h) =>
      checkL1Dual s4Qsl5Poly h (periodicTarget aCan sh 31) 46 25 1) s4P5Duals = true := by
  decide

/-! ### Howell Normal Form Verifier (Stages 4 & 5) -/

/-- Constructive Howell pivot divisibility-order identity: if `pv | m` and `pv > 0`,
    then `ord = m / pv` satisfies `ord * pv = m`. -/
theorem howell_pivot_order_reduction (m pv : Nat) (hdiv : m % pv = 0) :
    (m / pv) * pv = m := by
  have h := Nat.div_add_mod m pv
  rw [hdiv, Nat.add_zero, Nat.mul_comm] at h
  exact h

def firstNzColAux (idx : Nat) : List Nat -> Option Nat
  | [] => none
  | x :: xs => if x != 0 then some idx else firstNzColAux (idx + 1) xs

def subMulMod (m q : Nat) : List Nat -> List Nat -> List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => ((a + m - (q * b) % m) % m) :: subMulMod m q as bs

def howellReduce (m : Nat) (rem : List Nat) : List (List Nat × Nat) -> Bool
  | [] => allL (fun x => x == 0) rem
  | (row, pc) :: rest =>
    let rVal := nthNat rem pc
    let pv := nthNat row pc
    if pv == 0 || rVal % pv != 0 then false
    else howellReduce m (subMulMod m (rVal / pv) rem row) rest

def buildHowellPivots (m L : Nat) (prevPiv : Option Nat) :
    List (List Nat) -> List Nat -> Option (List (List Nat × Nat))
  | [], [] => some []
  | row :: rows, ordR :: ords =>
    if row.length != L || !(allL (fun x => x < m) row) then none
    else
      match firstNzColAux 0 row with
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

def checkHowellClosure (m : Nat) : List (List Nat × Nat) -> List Nat -> Bool
  | [], [] => true
  | (row, _) :: rest, ordR :: ords =>
    howellReduce m (mapL (fun x => (ordR * x) % m) row) rest && checkHowellClosure m rest ords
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

def dotRevMod (m : Nat) : List Nat -> List Nat -> Nat
  | [], _ => 0
  | _, [] => 0
  | c :: cs, x :: xs => (c * x + dotRevMod m cs xs) % m

def recurrenceGens (Q : List Int) (k m : Nat) (posIx : List Nat) : List (List Nat) :=
  let deg := Q.length - 1
  let nh := k - deg
  let mInt : Int := (m : Int)
  -- Precompute (-Q[deg-1], ..., -Q[0]) mod m so each step is a single structural dot!
  let negQRev : List Nat :=
    (mapL (fun t => Int.toNat ((((-nthInt Q t) % mInt) + mInt) % mInt)) (rangeFrom 0 deg)).reverse
  mapL (fun d =>
    let initRev : List Nat := (mapL (fun i => if i == d then 1 else 0) (rangeFrom 0 deg)).reverse
    let rec buildSeq (seqRev : List Nat) : Nat -> List Nat
      | 0 => seqRev.reverse
      | rem + 1 => buildSeq (dotRevMod m negQRev seqRev :: seqRev) rem
    let full := buildSeq initRev nh
    mapL (fun idx => nthNat full idx) posIx) (rangeFrom 0 deg)

def s4Basis33_r0 : List (List Nat) := [[1, 0, 0, 1, 3, 6, 10, 15, 21, 1, 9], [0, 1, 0, 6, 1, 21, 21, 10, 24, 18, 1], [0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18], [0, 0, 0, 9, 9, 9, 18, 18, 18, 0, 0]]
def s4Basis33_r1 : List (List Nat) := [[1, 0, 0, 1, 3, 6, 10, 15, 21, 1, 9], [0, 1, 0, 6, 1, 21, 21, 10, 24, 18, 1], [0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18], [0, 0, 0, 9, 9, 9, 18, 18, 18, 0, 0]]
def s4Basis39_r0 : List (List Nat) := [[1, 0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18, 1], [0, 1, 0, 6, 1, 21, 21, 10, 24, 18, 1, 9, 24], [0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18, 1, 12], [0, 0, 0, 9, 9, 9, 18, 18, 18, 0, 0, 0, 9]]
def s4Basis39_r1 : List (List Nat) := [[1, 0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18, 1], [0, 1, 0, 6, 1, 21, 21, 10, 24, 18, 1, 9, 24], [0, 0, 1, 3, 6, 10, 15, 21, 1, 9, 18, 1, 12], [0, 0, 0, 9, 9, 9, 18, 18, 18, 0, 0, 0, 9]]

/-- Exact kernel verification of the Stage-4 `m = 27` (`Z/27Z`, `D9`) Howell normal forms
    for `k = 33` and `k = 39` (`orders = [27, 27, 27, 3]`, collapsing `27^9` down to
    `59,049` words per family). -/
theorem stage4_howell_m27_certified :
    let o27 := [27, 27, 27, 3]
    let d9 := diffPoly 9
    checkHowell 27 s4Basis33_r0 o27 (recurrenceGens d9 33 27 [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30]) = true ∧
    checkHowell 27 s4Basis33_r1 o27 (recurrenceGens d9 33 27 [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31]) = true ∧
    checkHowell 27 s4Basis39_r0 o27 (recurrenceGens d9 39 27 [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36]) = true ∧
    checkHowell 27 s4Basis39_r1 o27 (recurrenceGens d9 39 27 [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37]) = true ∧
    27 * 27 * 27 * 3 = 59049 := by
  decide

/-! ## 5. Stage 5 (D = 16): P_0 Degree 47 < 50, Peeling, Non-Minimal u_3, & m = 3 Howell -/

def s5HP2_16 : List Int := [15960, 102270, 367385, 969682, 2082385, 3824299, 6185873, 8973196, 11797332, 14127649, 15403138, 15168903, 13208753, 9627309, 4853475, -437035, -5462395, -9507866, -12075718, -12978272, -12351887, -10589437, -8215977, -5753101, -3602223, -1982328, -931436, -355678, -99707, -15659]
def s5NonMinU3 : List (List Int × Nat × List Int) := [
  ([-2, 0, 2], 0, [266475433955589296028959097600, 2931229773511482256318550073600, 14059626110249760410084836911712, 47067513770912170219328731232432, 122554334643096946234201481538864, 266320069282316807977630830638824, 499108412885960076865352539829816, 827845595591575366281344983117344, 1233001013602377925403110244924256, 1669094569133247713459548092535824, 2067597946112135193370725078733776, 2357058321573467876008970803242624, 2478837791552627900997769459305312, 2408934477465993807605766251716200, 2161296121411395061317413493839733, 1787368084669105005170992634037951, 1356545174192551071614088723696264, 939739637271523730540635191631264, 588579092383765833518650680430562, 329341050806198167971294316427502, 161327288486267745671610158267120, 67288490621708159212062453730840, 22673670314391620596591106412825, 5640691487545616335064007298795, 803549715277758348757407630080, 0, 0]),
  ([-2, 0, 2], 1, [3956545665729532001625941673, 24118713882853725419761408323, 91891423645724554539248156376, 260870649965642272310068502736, 609637729346761488318133502490, 1222597330522009929805041422406, 2168758245333762491597842911840, 3462002693478917723756025249016, 5040450566683358225337324361745, 6750910364424576199513792776243, 8373935667672570579342033277552, 9661185684635177611502950775600, 10399430913230786812725118216104, 10460215773452304903953341619352, 9837244591080451415057632220532, 8644131332040915802491248336796, 7084679670048602889273367471961, 5399154365367431169561629824915, 3807953608001230469186337491280, 2469092774444191396628256121784, 1457808379468161211548059063602, 773464395279571233816425997006, 361482774090163018782169168404, 144495622191046047057563479668, 46953350865886892819128354233, 11293952643531763135501371339, 1577145473733928605538504704]),
  ([-2, 0, 2], 2, [0, 266475433955589296028959097600, 2931229773511482256318550073600, 14059626110249760410084836911712, 47067513770912170219328731232432, 122554334643096946234201481538864, 266320069282316807977630830638824, 499108412885960076865352539829816, 827845595591575366281344983117344, 1233001013602377925403110244924256, 1669094569133247713459548092535824, 2067597946112135193370725078733776, 2357058321573467876008970803242624, 2478837791552627900997769459305312, 2408934477465993807605766251716200, 2161296121411395061317413493839733, 1787368084669105005170992634037951, 1356545174192551071614088723696264, 939739637271523730540635191631264, 588579092383765833518650680430562, 329341050806198167971294316427502, 161327288486267745671610158267120, 67288490621708159212062453730840, 22673670314391620596591106412825, 5640691487545616335064007298795, 803549715277758348757407630080, 0]),
  ([-2, 1, 1], 0, [4066058446955096004, 44726642916506056044, 206113975480320331680, 681462906650685058944, 1763453946651612504360, 3832380098017405796268, 7183241984554307604620, 11899404516525796287952, 17626914181604555023644, 23618998498512771807761, 28793941955000798933791, 32124739479580277251848, 32870037307832822960016, 30914020974853990804278, 26691251632558396940826, 21132247362563908192804, 15260874744970986623492, 10000704461056036313679, 5878180425496342216429, 3063557509137426985016, 1380020708543102007624, 523234580789152978488, 155236943109163116168, 33092696326187645532, 3008426938744331412, 0, 0]),
  ([-2, 1, 1], 1, [0, -2461516448027229814340, -15183051598329152505716, -46399261628286416660216, -108662668550572378400795, -194113527352463404615265, -283028698490584448299184, -310806311927822779113360, -210838711193968950837381, 99838704444113310716397, 639408387326444324348956, 1383230047321102009300544, 2205678683917302765836511, 2958570078229882156228069, 3465820335150066576103064, 3628439675882500832226552, 3413149146510060288509577, 2901114337170759574708641, 2219299444465042280904906, 1525105591994420269913344, 930394176997243592209089, 499296375213052957444007, 229522752157591606421860, 88230632301771694382112, 26320035290145601482512, 5619499801310625558174, 510863618300965959834]),
  ([-2, 1, 1], 2, [0, 424589323792, 4670482561712, 19616587766424, 59097033729729, 144863504224851, 300935384102556, 550622021592050, 895874332541260, 1320090044304854, 1767634602731814, 2172740627643118, 2452102237694163, 2555098378130958, 2452102237694163, 2172740627643118, 1767634602731814, 1320090044304854, 895874332541260, 550622021592050, 300935384102556, 144863504224851, 59097033729729, 19616587766424, 4670482561712, 424589323792, 0])
]

def isShiftOrNeg3 (a0 a1 a2 b0 b1 b2 : Int) : Bool :=
  (a0 == b0 && a1 == b1 && a2 == b2) ||
  (a1 == b0 && a2 == b1 && a0 == b2) ||
  (a2 == b0 && a0 == b1 && a1 == b2) ||
  (-a0 == b0 && -a1 == b1 && -a2 == b2) ||
  (-a1 == b0 && -a2 == b1 && -a0 == b2) ||
  (-a2 == b0 && -a0 == b1 && -a1 == b2)

def kerPhi3Range2Ok : Bool :=
  allL (fun a0 => allL (fun a1 =>
    let a2 := -(a0 + a1)
    if (-2 <= a2 && a2 <= 2) && (a0 != 0 || a1 != 0 || a2 != 0) then
      isShiftOrNeg3 a0 a1 a2 (-2) 0 2 ||
      isShiftOrNeg3 a0 a1 a2 (-2) 1 1 ||
      isShiftOrNeg3 a0 a1 a2 (-1) 0 1
    else true) [-2, -1, 0, 1, 2]) [-2, -1, 0, 1, 2]

def s5R23Poly : List Int := [-1, 15, -104, 441, -1275, 2652, -4080, 4692, -3978, 2210, 0, -2210, 3978, -4692, 4080, -2652, 1275, -441, 104, -15, 1]
def s5Qsl16Poly : List Int := [-1, 11, -49, 99, -15, -363, 713, -187, -1258, 1870, -170, -2210, 2210, 170, -1870, 1258, 187, -713, 363, 15, -99, 49, -11, 1]

/-- Exact kernel verification of Stage 5 (`D = 16`, `k >= 50`, `U_max = 2/6561`):
    - `P_0 = Phi_2^4 Phi_3^2 Phi_4 Phi_5 Phi_7 Phi_11 Delta^17` has `deg = 47 < 50`, `L = 492`;
    - all 7 cyclotomic repeated-root peels (`L = 822, 1338, 1940, 2076, 3014, 2630, 2862 <= 3280`);
    - scale-invariant `q = 2` peel `h_p2_16` (`L = 3242146, |H(-1)| = 1026`, `<= 6561/2`);
    - slicer `Q_SL16 = Phi_2^6 Delta^17` (`L = 6946`, `2 * 6946 < 3 * 6561`, circulant `[6561, 0, -6561]`);
    - exhaustive `ker(Phi_3) cap {-2,-1,0,1,2}^3` classification (3 canonical orbits) and all
      6 non-minimal `u_3` duals at exact cap `6561/2`;
    - `K(16, {2}) = 50` and all 6 Stage-5 lift means (`37/218700` to `163/820125`) strictly
      beating Donahue's `1/6561`. -/
theorem stage5_peels_slicer_nonmin_and_means :
    let P0 := buildCycPoly 16 [2, 2, 2, 2, 3, 3, 4, 5, 7, 11]
    s5R23Poly = buildCycPoly 16 [2, 3] ∧
    s5Qsl16Poly = buildCycPoly 16 [2, 2, 2, 2, 2, 2] ∧
    P0.length - 1 = 47 ∧ 47 < 50 ∧
    polyHalfL1Ok P0 492 = true ∧
    checkPeelStep 16 [2, 2, 2, 2, 3, 3, 4, 5, 7] 11 [] 3280 50 822 = true ∧
    checkPeelStep 16 [2, 2, 2, 2, 3, 3, 4, 5] 7 [] 3280 50 1338 = true ∧
    checkPeelStep 16 [2, 2, 2, 2, 3, 3, 4] 5 [2] 3280 50 1940 = true ∧
    checkPeelStep 16 [2, 2, 2, 2, 3, 3] 4 [] 3280 50 2076 = true ∧
    checkPeelStep 16 [2, 2, 2, 2, 3] 3 [2] 3280 50 3014 = true ∧
    checkPeelStep 16 [2, 2, 2, 3] 2 [5] 3280 50 2630 = true ∧
    checkPeelStep 16 [2, 2, 3] 2 [5, 7] 3280 50 2862 = true ∧
    checkL1Dual s5R23Poly s5HP2_16 (periodicTarget [1, -1] 0 30) 50 6561 2 = true ∧
    polyHalfL1Ok s5Qsl16Poly 6946 = true ∧
    2 * 6946 < 3 * 6561 ∧
    circulantResidues s5Qsl16Poly 3 = [6561, 0, -6561] ∧
    kerPhi3Range2Ok = true ∧
    s5NonMinU3.length = 6 ∧
    allL (fun (aPer, sh, h) =>
      checkL1Dual s5Qsl16Poly h (periodicTarget aPer sh 27) 50 6561 2) s5NonMinU3 = true ∧
    KMixedSimple 16 [2] = 50 ∧
    ratEq (ratAdd (1, 1) (ratAdd (1, 3) (-2 * 67, 3 * 200))) (6561 * 37, 218700) = true ∧
    ratEq (ratAdd (1, 1) (ratAdd (1, 3) (-2 * 9, 3 * 50))) (6561 * 91, 492075) = true ∧
    ratEq (ratAdd (1, 1) (ratAdd (1, 3) (-2 * 17, 3 * 200))) (6561 * 383, 1968300) = true ∧
    ratEq (ratAdd (1, 1) (ratAdd (1, 3) (-2 * 9, 3 * 125))) (6561 * 482, 2460375) = true ∧
    ratEq (ratAdd (1, 1) (ratAdd (1, 3) (-2 * 27, 3 * 500))) (6561 * 973, 4920750) = true ∧
    ratEq (ratAdd (1, 1) (ratAdd (1, 3) (-2 * 11, 3 * 250))) (6561 * 163, 820125) = true ∧
    ratLt (1, 6561) (37, 218700) = true ∧
    ratLt (37, 218700) (91, 492075) = true ∧
    ratLt (91, 492075) (383, 1968300) = true ∧
    ratLt (383, 1968300) (482, 2460375) = true ∧
    ratLt (482, 2460375) (973, 4920750) = true ∧
    ratLt (973, 4920750) (163, 820125) = true := by
  decide

def s5Basis50_r0 : List (List Nat) := [[1, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2], [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1]]
def s5Basis50_r1 : List (List Nat) := [[1, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2], [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1]]
def s5Basis62_r0 : List (List Nat) := [[1, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1, 2, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 0, 0, 0]]
def s5Basis62_r1 : List (List Nat) := [[1, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1, 2, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 0, 0, 0]]

/-- Exact `C(n, k) mod 3` via Lucas's theorem (base-3 digits, bounded 4 steps for `n < 81`). -/
def chooseMod3Digit (a b : Nat) : Nat :=
  if b > a then 0 else if b == 0 || b == a then 1 else 2

def chooseMod3 (n k : Nat) : Nat :=
  let rec go (a b : Nat) : Nat -> Nat
    | 0 => 1
    | fuel + 1 => (chooseMod3Digit (a % 3) (b % 3) * go (a / 3) (b / 3) fuel) % 3
  go n k 4

/-- Exact 18-dimensional `F_3`-basis of `ker(Phi_2 Delta^17)` projected onto `posIx`:
    the 17 binomial polynomials `i -> C(i, d) mod 3` (`0 <= d <= 16`, annihilated by `Delta^17`)
    together with the alternating vector `i -> (-1)^i mod 3` (annihilated by `Phi_2`). -/
def phi2D17Mod3Gens (posIx : List Nat) : List (List Nat) :=
  let polyCols := mapL (fun d => mapL (fun i => chooseMod3 i d) posIx) (rangeFrom 0 17)
  let altCol := mapL (fun i => if i % 2 == 0 then 1 else 2) posIx
  appendL polyCols [altCol]

/-- Exact kernel verification of the Stage-5 `m = 3` (`Z/3Z`, `Phi_2 Delta^17`) Howell normal
    forms at `k = 50` and `k = 62` (`orders = [3, 3, 3, 3, 3, 3, 3]`, collapsing `3^18` down
    to `2,187` words per family). -/
theorem stage5_howell_m3_certified :
    let o3 := [3, 3, 3, 3, 3, 3, 3]
    checkHowell 3 s5Basis50_r0 o3 (phi2D17Mod3Gens [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48]) = true ∧
    checkHowell 3 s5Basis50_r1 o3 (phi2D17Mod3Gens [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46, 49]) = true ∧
    checkHowell 3 s5Basis62_r0 o3 (phi2D17Mod3Gens [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60]) = true ∧
    checkHowell 3 s5Basis62_r1 o3 (phi2D17Mod3Gens [1, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46, 49, 52, 55, 58, 61]) = true ∧
    3 ^ 7 = 2187 := by
  decide

/-! ## 6. Stage 6 (D = 32): Mersenne Prime P_61, Mod-11 Classification, Shape Coverage, & k = 64 -/

def mersenneP61 : Nat := 2 ^ 61 - 1

def lucasLehmerStep (M : Nat) (s : Nat) : Nat -> Nat
  | 0 => s
  | n + 1 => lucasLehmerStep M ((s * s + M - 2) % M) n

def checkLLChain (M : Nat) : Nat -> List Nat -> Bool
  | s, [] => s == 0
  | s, nxt :: rest => (nxt == (s * s + M - 2) % M) && checkLLChain M nxt rest

private theorem checkLLChain_sound (M : Nat) :
    ∀ (xs : List Nat) (s : Nat), checkLLChain M s xs = true -> lucasLehmerStep M s xs.length = 0
  | [], s, h => by
    simp only [checkLLChain, beq_iff_eq] at h
    exact h
  | nxt :: rest, s, h => by
    simp only [checkLLChain, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, lucasLehmerStep]
    rw [← h.1]
    exact checkLLChain_sound M rest nxt h.2

def llChain61 : List Nat := [
  14,
  194,
  37634,
  1416317954,
  2005956546822746114,
  360360107812989935,
  21902747593568545,
  1740602589084945420,
  1337198076820436604,
  2247350346121565718,
  83171871456026787,
  582723273476042577,
  389768199659558512,
  1660083560587298637,
  1309051187682605027,
  2060268568186095243,
  1727984905136219803,
  1123503237312787381,
  720442006828744208,
  1762244237164037571,
  675035788244419149,
  403242138936649547,
  23218429299703654,
  2303338777166369587,
  1807999318695779203,
  2117213806962939560,
  608422148964310898,
  1994472770237557072,
  505071132657882993,
  1458686264893839860,
  828943682511799464,
  1873899805900111440,
  2100166639529159434,
  1690337638073925992,
  1850462809098646917,
  655691867230185654,
  1312985360173846259,
  555029261697599761,
  361044435199227874,
  526190922173809863,
  1323436870952128874,
  891169157258972721,
  185842366834216629,
  222804261526276637,
  991039614021822014,
  481713520561357424,
  1344980214107405881,
  1970899971015200366,
  1072613472477948613,
  1908660977355480791,
  863790468803724241,
  2198539655050736259,
  1534797684548241153,
  257154353612781495,
  2098355710732986488,
  1394647967359914492,
  1080792493261747995,
  2147483648,
  0
]

/-- Exact Lucas-Lehmer primality check for the Mersenne prime `P_61 = 2^61 - 1`
    (`s_{59} = lucasLehmerStep P_61 4 59 = 0`), together with the exact non-wraparound bound
    `max |Delta^33 1_S| <= 2^32 < P_61` and local-ring Lagrange invertibility bound `62 < P_61`. -/
theorem stage6_mersenne_p61_primality_and_bounds :
    mersenneP61 = 2305843009213693951 ∧
    lucasLehmerStep mersenneP61 4 59 = 0 ∧
    fastChoose 33 16 = 1166803110 ∧
    2 ^ 32 < mersenneP61 ∧
    62 < mersenneP61 := by
  have hchain : checkLLChain mersenneP61 4 llChain61 = true := by decide
  have hlen : llChain61.length = 59 := by decide
  have hll : lucasLehmerStep mersenneP61 4 59 = 0 := by
    rw [← hlen]
    exact checkLLChain_sound mersenneP61 llChain61 4 hchain
  exact ⟨by decide, hll, by decide, by decide, by decide⟩

def d3Elem (v0 v1 v2 v3 : Nat) : Nat :=
  (v3 + 3 * v1 + 33 - (3 * v2 + v0)) % 11

def ind (x b : Nat) : Nat := if x == b then 1 else 0

def invMod11 (x : Nat) : Nat :=
  match x % 11 with
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10
  | _ => 0

def col2Prop (a0 a1 b0 b1 : Nat) : Bool := (a0 * b1) % 11 == (a1 * b0) % 11
def col3Prop (a0 a1 a2 b0 b1 b2 : Nat) : Bool :=
  (a0 * b1) % 11 == (a1 * b0) % 11 &&
  (a0 * b2) % 11 == (a2 * b0) % 11 &&
  (a1 * b2) % 11 == (a2 * b1) % 11

def isRatio128Triple (r0 r1 r2 : Nat) : Bool :=
  r0 != 0 && r1 != 0 && r2 != 0 &&
  let ok (x y z : Nat) := let iv := invMod11 x; (y * iv) % 11 == 2 && (z * iv) % 11 == 8
  ok r0 r1 r2 || ok r0 r2 r1 || ok r1 r0 r2 || ok r1 r2 r0 || ok r2 r0 r1 || ok r2 r1 r0

def isExact128Triple (r0 r1 r2 : Nat) : Bool :=
  r0 != 0 && let iv := invMod11 r0; (r1 * iv) % 11 == 2 && (r2 * iv) % 11 == 8

def checkKer5 : Bool :=
  allL (fun a => allL (fun b => allL (fun c => allL (fun d => allL (fun e =>
    if d3Elem a b c d == 0 && d3Elem b c d e == 0 then
      a == b && b == c && c == d && d == e
    else true) [0,1]) [0,1]) [0,1]) [0,1]) [0,1]

def checkKer6 : Bool :=
  allL (fun a => allL (fun b => allL (fun c => allL (fun d => allL (fun e => allL (fun f =>
    if d3Elem a b c d == 0 && d3Elem b c d e == 0 && d3Elem c d e f == 0 then
      a == b && b == c && c == d && d == e && e == f
    else true) [0,1]) [0,1]) [0,1]) [0,1]) [0,1]) [0,1]

def check4Col5 : Bool :=
  allL (fun b => allL (fun c => allL (fun d => allL (fun e =>
    -- a = 0 WLOG; all 4 colors {0,1,2,3} must appear
    let has1 := b == 1 || c == 1 || d == 1 || e == 1
    let has2 := b == 2 || c == 2 || d == 2 || e == 2
    let has3 := b == 3 || c == 3 || d == 3 || e == 3
    if !(has1 && has2 && has3) then true
    else
      let x0 := d3Elem (ind 0 0) (ind b 0) (ind c 0) (ind d 0)
      let y0 := d3Elem (ind b 0) (ind c 0) (ind d 0) (ind e 0)
      let x1 := d3Elem (ind 0 1) (ind b 1) (ind c 1) (ind d 1)
      let y1 := d3Elem (ind b 1) (ind c 1) (ind d 1) (ind e 1)
      let x2 := d3Elem (ind 0 2) (ind b 2) (ind c 2) (ind d 2)
      let y2 := d3Elem (ind b 2) (ind c 2) (ind d 2) (ind e 2)
      let x3 := d3Elem (ind 0 3) (ind b 3) (ind c 3) (ind d 3)
      let y3 := d3Elem (ind b 3) (ind c 3) (ind d 3) (ind e 3)
      !(col2Prop x0 y0 x1 y1 && col2Prop x0 y0 x2 y2 && col2Prop x0 y0 x3 y3 &&
        col2Prop x1 y1 x2 y2 && col2Prop x1 y1 x3 y3 && col2Prop x2 y2 x3 y3)
  ) [0,1,2,3]) [0,1,2,3]) [0,1,2,3]) [0,1,2,3]

def check4Col6 : Bool :=
  allL (fun b => allL (fun c => allL (fun d => allL (fun e => allL (fun f =>
    let has1 := b == 1 || c == 1 || d == 1 || e == 1 || f == 1
    let has2 := b == 2 || c == 2 || d == 2 || e == 2 || f == 2
    let has3 := b == 3 || c == 3 || d == 3 || e == 3 || f == 3
    if !(has1 && has2 && has3) then true
    else
      let x0 := d3Elem (ind 0 0) (ind b 0) (ind c 0) (ind d 0)
      let y0 := d3Elem (ind b 0) (ind c 0) (ind d 0) (ind e 0)
      let z0 := d3Elem (ind c 0) (ind d 0) (ind e 0) (ind f 0)
      let x1 := d3Elem (ind 0 1) (ind b 1) (ind c 1) (ind d 1)
      let y1 := d3Elem (ind b 1) (ind c 1) (ind d 1) (ind e 1)
      let z1 := d3Elem (ind c 1) (ind d 1) (ind e 1) (ind f 1)
      let x2 := d3Elem (ind 0 2) (ind b 2) (ind c 2) (ind d 2)
      let y2 := d3Elem (ind b 2) (ind c 2) (ind d 2) (ind e 2)
      let z2 := d3Elem (ind c 2) (ind d 2) (ind e 2) (ind f 2)
      let x3 := d3Elem (ind 0 3) (ind b 3) (ind c 3) (ind d 3)
      let y3 := d3Elem (ind b 3) (ind c 3) (ind d 3) (ind e 3)
      let z3 := d3Elem (ind c 3) (ind d 3) (ind e 3) (ind f 3)
      !(col3Prop x0 y0 z0 x1 y1 z1 && col3Prop x0 y0 z0 x2 y2 z2 && col3Prop x0 y0 z0 x3 y3 z3 &&
        col3Prop x1 y1 z1 x2 y2 z2 && col3Prop x1 y1 z1 x3 y3 z3 && col3Prop x2 y2 z2 x3 y3 z3)
  ) [0,1,2,3]) [0,1,2,3]) [0,1,2,3]) [0,1,2,3]) [0,1,2,3]

def check3Col5 : Bool :=
  allL (fun a => allL (fun b => allL (fun c => allL (fun d => allL (fun e =>
    let has0 := a == 0 || b == 0 || c == 0 || d == 0 || e == 0
    let has1 := a == 1 || b == 1 || c == 1 || d == 1 || e == 1
    let has2 := a == 2 || b == 2 || c == 2 || d == 2 || e == 2
    if !(has0 && has1 && has2) then true
    else
      let x0 := d3Elem (ind a 0) (ind b 0) (ind c 0) (ind d 0)
      let y0 := d3Elem (ind b 0) (ind c 0) (ind d 0) (ind e 0)
      let x1 := d3Elem (ind a 1) (ind b 1) (ind c 1) (ind d 1)
      let y1 := d3Elem (ind b 1) (ind c 1) (ind d 1) (ind e 1)
      let x2 := d3Elem (ind a 2) (ind b 2) (ind c 2) (ind d 2)
      let y2 := d3Elem (ind b 2) (ind c 2) (ind d 2) (ind e 2)
      let inM5 :=
        (a == 0 && b == 2 && c == 1 && d == 1 && e == 2) ||
        (a == 2 && b == 0 && c == 1 && d == 0 && e == 2) ||
        (a == 2 && b == 1 && c == 1 && d == 2 && e == 0)
      let rk1 := col2Prop x0 y0 x1 y1 && col2Prop x0 y0 x2 y2 && col2Prop x1 y1 x2 y2
      if !rk1 then !inM5
      else
        let (r0, r1, r2) := if x0 != 0 || x1 != 0 || x2 != 0 then (x0, x1, x2) else (y0, y1, y2)
        let exact128 := isExact128Triple r0 r1 r2
        isRatio128Triple r0 r1 r2 && (exact128 == inM5)
  ) [0,1,2]) [0,1,2]) [0,1,2]) [0,1,2]) [0,1,2]

def check3Col6 : Bool :=
  allL (fun a => allL (fun b => allL (fun c => allL (fun d => allL (fun e => allL (fun f =>
    let has0 := a == 0 || b == 0 || c == 0 || d == 0 || e == 0 || f == 0
    let has1 := a == 1 || b == 1 || c == 1 || d == 1 || e == 1 || f == 1
    let has2 := a == 2 || b == 2 || c == 2 || d == 2 || e == 2 || f == 2
    if !(has0 && has1 && has2) then true
    else
      let x0 := d3Elem (ind a 0) (ind b 0) (ind c 0) (ind d 0)
      let y0 := d3Elem (ind b 0) (ind c 0) (ind d 0) (ind e 0)
      let z0 := d3Elem (ind c 0) (ind d 0) (ind e 0) (ind f 0)
      let x1 := d3Elem (ind a 1) (ind b 1) (ind c 1) (ind d 1)
      let y1 := d3Elem (ind b 1) (ind c 1) (ind d 1) (ind e 1)
      let z1 := d3Elem (ind c 1) (ind d 1) (ind e 1) (ind f 1)
      let x2 := d3Elem (ind a 2) (ind b 2) (ind c 2) (ind d 2)
      let y2 := d3Elem (ind b 2) (ind c 2) (ind d 2) (ind e 2)
      let z2 := d3Elem (ind c 2) (ind d 2) (ind e 2) (ind f 2)
      let inM6 := a == 0 && b == 2 && c == 1 && d == 1 && e == 2 && f == 0
      let rk1 := col3Prop x0 y0 z0 x1 y1 z1 && col3Prop x0 y0 z0 x2 y2 z2 && col3Prop x1 y1 z1 x2 y2 z2
      if !rk1 then !inM6
      else
        let (r0, r1, r2) :=
          if x0 != 0 || x1 != 0 || x2 != 0 then (x0, x1, x2)
          else if y0 != 0 || y1 != 0 || y2 != 0 then (y0, y1, y2)
          else (z0, z1, z2)
        let exact128 := isExact128Triple r0 r1 r2
        isRatio128Triple r0 r1 r2 && (exact128 == inM6)
  ) [0,1,2]) [0,1,2]) [0,1,2]) [0,1,2]) [0,1,2]) [0,1,2]

/-- Exhaustive kernel verification over `F_11` of the Mod-11 Block-Diagonal classification
    on lengths `L = 5` and `L = 6` (Theorem 7.3):
    - `ker(Delta^3)` on `{0, 1}^L` consists strictly of constants;
    - ZERO 4-block colorings have `rank_{F_11}(Delta^3) <= 1`;
    - EVERY rank-`<= 1` 3-block coloring belongs to the unique projective ratio class
      `(1 : 2 : 8) mod 11` (`1 + 2 + 8 = 11 == 0 mod 11`), with exact canonical lists
      `M6 = [[0, 2, 1, 1, 2, 0]]` and `M5 = [[0, 2, 1, 1, 2], [2, 0, 1, 0, 2], [2, 1, 1, 2, 0]]`. -/
theorem stage6_mod11_f11_classification :
    checkKer5 = true ∧
    checkKer6 = true ∧
    check4Col5 = true ∧
    check4Col6 = true ∧
    check3Col5 = true ∧
    check3Col6 = true ∧
    (1 + 2 + 8) % 11 = 0 := by
  decide

def maxSmallSum (k r m : Nat) : Nat :=
  let q := k / r
  let rem := k % r
  let extra := if m > r - rem then m - (r - rem) else 0
  m * q + extra

def checkStage6Coverage (k gNum gDen : Nat) (elim : List (Nat × Nat)) : Bool :=
  allL (fun t =>
    allL (fun r =>
      if maxSmallSum k r (t + 1) >= k - 32 && (r - 1 - t) * gDen > gNum * (r - 1) then
        anyL (fun p => p.1 == t && p.2 == r) elim
      else true) (rangeFrom (t + 2) (k + 1 - (t + 2)))) (rangeFrom 1 (k - 1))

/-- Exact automated Stage-6 shape coverage across all 10 Tier-6 threshold transitions
    (`k = 37..63`), explicit verification of Donahue's uncovered `(1, 8)` gap shapes at
    `k = 39` and `k = 40`, and `k = 63` Case-2 Diophantine emptiness (`6a + 5b = 31`). -/
theorem stage6_shape_coverage_and_gap_audit :
    checkStage6Coverage 37 8 9 [(1, 12), (1, 11)] = true ∧
    checkStage6Coverage 39 16 19 [(1, 10), (1, 9), (1, 8)] = true ∧
    checkStage6Coverage 41 5 6 [(1, 8)] = true ∧
    checkStage6Coverage 42 4 5 [(1, 8), (1, 7)] = true ∧
    checkStage6Coverage 45 4 5 [] = true ∧
    checkStage6Coverage 48 3 4 [(1, 6)] = true ∧
    checkStage6Coverage 49 3 4 [] = true ∧
    checkStage6Coverage 53 2 3 [] = true ∧
    checkStage6Coverage 57 3 5 [(1, 4)] = true ∧
    checkStage6Coverage 63 4 7 [(1, 4)] = true ∧
    (2 + 5 + 5 + 5 + 5 + 5 + 5 + 7 = 39 ∧ 2 + 5 >= 39 - 32) ∧
    (3 + 5 + 5 + 5 + 5 + 5 + 5 + 7 = 40 ∧ 3 + 5 >= 40 - 32) ∧
    (5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 = 40 ∧ 5 + 5 >= 40 - 32) ∧
    allL (fun a => allL (fun b => 6 * a + 5 * b != 31) (rangeFrom 0 4)) (rangeFrom 0 9) = true := by
  decide

/-- Constructive algebraic core of the `k = 64 -> gamma_{64, 32} = 1/2` even-endpoint graph
    bound (`D = 32`, `2D = 64`, `periodic-lifts` Proposition 11):
    (1) `X^2 - Y = c^2 * G` implies `(X - c * S) * (X + c * S) = Y - c^2 * (S^2 - G)`;
    (2) any weighted 3-term relation `a * Su + b * Sw = (a + b) * Sv` is preserved under
        affine scaling `X = c * S + e`;
    (3) the Tier-6 endpoint parameters satisfy `D = 32 >= 4`, `D % 2 = 0`, `2 * D = 64`,
        `2 * D - 2 = 62 > 32`, and `1/2 < 4/7`. -/
theorem stage6_k64_even_graph_algebra (X Y c S G a b Su Sv Sw e : Int)
    (hXY : X * X - Y = c * c * G)
    (htriple : a * Su + b * Sw = (a + b) * Sv) :
    (X - c * S) * (X + c * S) = Y - c * c * (S * S - G) ∧
    a * (c * Su + e) + b * (c * Sw + e) = (a + b) * (c * Sv + e) ∧
    32 >= 4 ∧ 32 % 2 = 0 ∧ 2 * 32 = 64 ∧ 2 * 32 - 2 > 32 ∧ 1 * 7 < 4 * 2 := by
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · have h1 : (X - c * S) * (X + c * S) = X * X - (c * S) * (c * S) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (c * S) X]
      omega
    have h2 : (c * S) * (c * S) = c * c * (S * S) := by
      rw [Int.mul_assoc, Int.mul_left_comm S c S, ← Int.mul_assoc]
    have h3 : c * c * (S * S - G) = c * c * (S * S) - c * c * G := Int.mul_sub (c * c) (S * S) G
    rw [h1, h2, h3]
    omega
  · rw [Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : a * (c * Su) = c * (a * Su) := by rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    have h2 : b * (c * Sw) = c * (b * Sw) := by rw [← Int.mul_assoc, Int.mul_comm b c, Int.mul_assoc]
    have h3 : (a + b) * (c * Sv) = c * ((a + b) * Sv) := by
      rw [← Int.mul_assoc, Int.mul_comm (a + b) c, Int.mul_assoc]
    have h4 : a * e + b * e = (a + b) * e := (Int.add_mul a b e).symm
    rw [h1, h2, h3]
    have h5 : c * (a * Su) + c * (b * Sw) = c * (a * Su + b * Sw) := (Int.mul_add c _ _).symm
    have h6 : c * (a * Su) + a * e + (c * (b * Sw) + b * e) =
              (c * (a * Su) + c * (b * Sw)) + (a * e + b * e) := by omega
    rw [h6, h5, htriple, h4]

/-! ## 7. Exact 24-Term atanh Logarithm Bounds & All 32 Tier-6 World Records (k = 33..64) -/

structure QPos where
  num : Nat
  den : Nat
  deriving Repr

/-- Exact least common multiple of the odd integers `1, 3, 5, ..., 49`, giving `< 2 * 10^(-25)`
    enclosure width on `[1, 2)` (`z < 1/3`). -/
def oddLcm24 : Nat :=
  27 * 25 * 49 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47

theorem oddLcm24_divisible :
    allL (fun m => oddLcm24 % (2 * m + 1) == 0) (rangeFrom 0 25) = true := by
  decide

def atanhPartialNum (p q L : Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => atanhPartialNum p q L m * (q * q) + (L / (2 * m + 1)) * (p ^ (2 * m + 1))

def lnAtanhLo24 (a b : Nat) : QPos :=
  let g := Nat.gcd (a - b) (a + b)
  let p := (a - b) / g
  let q := (a + b) / g
  { num := 2 * atanhPartialNum p q oddLcm24 24
    den := oddLcm24 * (q ^ 47) }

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
def qLeProp (x y : QPos) : Prop := x.num * y.den <= y.num * x.den
def qLtProp (x y : QPos) : Prop := x.num * y.den < y.num * x.den
def qMul (x y : QPos) : QPos := { num := x.num * y.num, den := x.den * y.den }
def qDiv (x y : QPos) : QPos := { num := x.num * y.den, den := x.den * y.num }
def qAddNat (n : Nat) (x : QPos) : QPos := { num := n * x.den + x.num, den := x.den }

def reducePow2 (a b : Nat) : Nat -> Nat × Nat × Nat
  | 0 => (0, a, b)
  | fuel + 1 =>
    if a >= 2 * b then
      let (k, a', b') := reducePow2 a (2 * b) fuel
      (k + 1, a', b')
    else
      (0, a, b)

def ln2Lo24 : QPos := lnAtanhLo24 2 1
def ln2Hi24 : QPos := lnAtanhHi24 2 1

/-- Provable exact rational upper bound on `log_2(den / num) = log_2(1 / rho)` via 24-term `atanh`. -/
def log2InvHi24 (num den : Nat) : QPos :=
  let (k, a, b) := reducePow2 den num 20
  if a == b then
    { num := k, den := 1 }
  else
    qAddNat k (qDiv (lnAtanhHi24 a b) ln2Lo24)

def microPow6 (m : Nat) : QPos :=
  { num := m ^ 6, den := (1000000 : Nat) ^ 6 }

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
  have h1 : x.num * z.den * y.den <= y.num * z.den * x.den := by
    have h := Nat.mul_le_mul_right z.den hxy
    rw [Nat.mul_right_comm x.num y.den z.den, Nat.mul_right_comm y.num x.den z.den] at h
    exact h
  have h2 : y.num * z.den * x.den < z.num * x.den * y.den := by
    have h := Nat.mul_lt_mul_of_pos_right hyz hx
    rw [Nat.mul_right_comm z.num y.den x.den] at h
    exact h
  exact nat_lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)

/-- Constructive Rankin composition monotone transfer for Tier 6 (`n = 6`, zero `Classical.choice`):
    if `l_j <= h_j` (`j = 1..5`) and `6^6 * 32 * gamma * h_1 * h_2 * h_3 * h_4 * h_5 < C_cert^6`,
    then `6^6 * 32 * gamma * l_1 * l_2 * l_3 * l_4 * l_5 < C_cert^6`. -/
theorem rankin_monotone_transfer_n6
    {coeff l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 target : QPos}
    (hc : 0 < coeff.den)
    (hd1 : 0 < l1.den) (hd2 : 0 < l2.den) (hd3 : 0 < l3.den) (hd4 : 0 < l4.den) (hd5 : 0 < l5.den)
    (hle1 : qLeProp l1 h1) (hle2 : qLeProp l2 h2) (hle3 : qLeProp l3 h3)
    (hle4 : qLeProp l4 h4) (hle5 : qLeProp l5 h5)
    (hlt : qLtProp (qMul coeff (qMul h1 (qMul h2 (qMul h3 (qMul h4 h5))))) target) :
    qLtProp (qMul coeff (qMul l1 (qMul l2 (qMul l3 (qMul l4 l5))))) target := by
  have hcoeff : qLeProp coeff coeff := Nat.le_refl _
  have h45 := qMul_le_qMul hle4 hle5
  have h345 := qMul_le_qMul hle3 h45
  have h2345 := qMul_le_qMul hle2 h345
  have h12345 := qMul_le_qMul hle1 h2345
  have hall := qMul_le_qMul hcoeff h12345
  have hden : 0 < (qMul coeff (qMul l1 (qMul l2 (qMul l3 (qMul l4 l5))))).den :=
    Nat.mul_pos hc (Nat.mul_pos hd1 (Nat.mul_pos hd2 (Nat.mul_pos hd3 (Nat.mul_pos hd4 hd5))))
  exact qLt_of_qLe_of_qLt hden hall hlt

-- Precomputed 24-term exact rational logarithm upper bounds (22 distinct densities across k = 33..64).
def lg_9_10          : QPos := log2InvHi24 9 10
def lg_10_11         : QPos := log2InvHi24 10 11

def lg_613_1120      : QPos := log2InvHi24 613 1120
def lg_387_700       : QPos := log2InvHi24 387 700
def lg_863_1500      : QPos := log2InvHi24 863 1500
def lg_6059_10500    : QPos := log2InvHi24 6059 10500
def lg_6077_10500    : QPos := log2InvHi24 6077 10500
def lg_487_840       : QPos := log2InvHi24 487 840
def lg_4631_7800     : QPos := log2InvHi24 4631 7800

def lg_1_5           : QPos := log2InvHi24 1 5
def lg_1_4           : QPos := log2InvHi24 1 4

def lg_7421_583200   : QPos := log2InvHi24 7421 583200
def lg_37249_2916000 : QPos := log2InvHi24 37249 2916000
def lg_13_800        : QPos := log2InvHi24 13 800
def lg_1_25          : QPos := log2InvHi24 1 25

def lg_1_65536       : QPos := log2InvHi24 1 65536
def lg_37_218700     : QPos := log2InvHi24 37 218700
def lg_91_492075     : QPos := log2InvHi24 91 492075
def lg_383_1968300   : QPos := log2InvHi24 383 1968300
def lg_482_2460375   : QPos := log2InvHi24 482 2460375
def lg_973_4920750   : QPos := log2InvHi24 973 4920750
def lg_163_820125    : QPos := log2InvHi24 163 820125

-- Note 6^6 * 32 = 46656 * 32 = 1492992.
def checkN6 (l1 l2 l4 l8 l16 : QPos) (gNum gDen cCert cDonahue : Nat) : Bool :=
  let prod5 := qMul l1 (qMul l2 (qMul l4 (qMul l8 l16)))
  let lhs := qMul { num := 1492992 * gNum, den := gDen } prod5
  cCert < cDonahue && qLt lhs (microPow6 cCert)

theorem enclosures_24term_well_formed :
    6 ^ 6 * 32 = 1492992 ∧
    ln2Lo24.den > 0 ∧ ln2Hi24.den > 0 ∧ qLt ln2Lo24 ln2Hi24 = true ∧
    lg_1_4.num = 2 ∧ lg_1_4.den = 1 ∧
    lg_1_65536.num = 16 ∧ lg_1_65536.den = 1 := by
  decide

/-- Certified 24-term `atanh` kernel verification of the first 16 Tier-6 world records
    (`k = 33..48`), strictly beating Donahue's live Dec 16 Tier-6 table on every row. -/
theorem certify_tier6_records_k33_to_k48 :
    checkN6 lg_9_10  lg_613_1120   lg_1_5 lg_7421_583200   lg_1_65536  1  1 18939776 21090997 = true ∧ -- k=33..36
    checkN6 lg_9_10  lg_613_1120   lg_1_5 lg_7421_583200   lg_1_65536  8  9 18571604 20191938 = true ∧ -- k=37
    checkN6 lg_10_11 lg_387_700    lg_1_5 lg_7421_583200   lg_1_65536  8  9 18212696 20191938 = true ∧ -- k=38
    checkN6 lg_10_11 lg_387_700    lg_1_5 lg_37249_2916000 lg_1_65536 16 19 18046644 20010802 = true ∧ -- k=39..40
    checkN6 lg_10_11 lg_387_700    lg_1_5 lg_37249_2916000 lg_1_65536  5  6 18015176 20010802 = true ∧ -- k=41
    checkN6 lg_10_11 lg_387_700    lg_1_5 lg_37249_2916000 lg_1_65536  4  5 17893023 20010802 = true ∧ -- k=42
    checkN6 lg_10_11 lg_387_700    lg_1_5 lg_37249_2916000 lg_1_65536  4  5 17893023 19975909 = true ∧ -- k=43
    checkN6 lg_10_11 lg_863_1500   lg_1_5 lg_13_800        lg_1_65536  4  5 17520059 19975909 = true ∧ -- k=44
    checkN6 lg_10_11 lg_863_1500   lg_1_5 lg_13_800        lg_1_65536  4  5 17520059 19429800 = true ∧ -- k=45
    checkN6 lg_10_11 lg_863_1500   lg_1_5 lg_1_25          lg_1_65536  4  5 16814191 18730040 = true ∧ -- k=46..47
    checkN6 lg_10_11 lg_6059_10500 lg_1_5 lg_1_25          lg_1_65536  3  4 16619346 18730040 = true ∧ -- k=48
    21090997 - 18939776 = 2151221 ∧
    20191938 - 18571604 = 1620334 ∧
    19975909 - 17520059 = 2455850 := by
  decide

/-- Certified 24-term `atanh` kernel verification of the remaining 16 Tier-6 world records
    (`k = 49..64`), breaking `15.0` at `k = 58` (`14.931593`) and reaching `14.373336` at
    `k = 64` (strictly more than `57.65%` below O'Bryant's `6 * 2^(5/2)`). -/
theorem certify_tier6_records_k49_to_k64 :
    checkN6 lg_10_11 lg_6059_10500 lg_1_5 lg_1_25 lg_1_65536    3 4 16619346 18286901 = true ∧ -- k=49
    checkN6 lg_10_11 lg_6059_10500 lg_1_5 lg_1_25 lg_37_218700  3 4 15955637 17591584 = true ∧ -- k=50
    checkN6 lg_10_11 lg_6059_10500 lg_1_5 lg_1_25 lg_91_492075  3 4 15928263 17591584 = true ∧ -- k=51
    checkN6 lg_10_11 lg_6077_10500 lg_1_5 lg_1_25 lg_91_492075  3 4 15913909 17591584 = true ∧ -- k=52
    checkN6 lg_10_11 lg_6077_10500 lg_1_5 lg_1_25 lg_91_492075  2 3 15604557 17249620 = true ∧ -- k=53
    checkN6 lg_10_11 lg_6077_10500 lg_1_5 lg_1_25 lg_383_1968300 2 3 15589124 17249620 = true ∧ -- k=54..55
    checkN6 lg_10_11 lg_487_840    lg_1_5 lg_1_25 lg_482_2460375 2 3 15578854 17249620 = true ∧ -- k=56
    checkN6 lg_10_11 lg_487_840    lg_1_5 lg_1_25 lg_482_2460375 3 5 15307676 16932148 = true ∧ -- k=57
    checkN6 lg_10_11 lg_487_840    lg_1_4 lg_1_25 lg_482_2460375 3 5 14931593 16932148 = true ∧ -- k=58..59
    checkN6 lg_10_11 lg_487_840    lg_1_4 lg_1_25 lg_973_4920750 3 5 14928883 16932148 = true ∧ -- k=60..61
    checkN6 lg_10_11 lg_4631_7800  lg_1_4 lg_1_25 lg_163_820125  3 5 14816801 16932148 = true ∧ -- k=62
    checkN6 lg_10_11 lg_4631_7800  lg_1_4 lg_1_25 lg_163_820125  4 7 14696804 16932148 = true ∧ -- k=63
    checkN6 lg_10_11 lg_4631_7800  lg_1_4 lg_1_25 lg_163_820125  1 2 14373336 16139458 = true ∧ -- k=64
    16139458 - 14373336 = 1766122 ∧
    14373336 ^ 2 * 10000 ^ 2 < 4235 ^ 2 * 1152 * 1000000 ^ 2 := by
  decide

end TierSixLifts

#print axioms TierSixLifts.stage1_exact_affine_theta1
#print axioms TierSixLifts.stage1_double_reflection_involution
#print axioms TierSixLifts.stage1_r9_r10_grids_and_parameters
#print axioms TierSixLifts.stage2_bt_case_bounds
#print axioms TierSixLifts.stage2_twosided_dual_strict_bound
#print axioms TierSixLifts.stage2_trees_fine_wilf_orbits_and_means
#print axioms TierSixLifts.stage3_q4_norm_thresholds_and_u5_orbits
#print axioms TierSixLifts.stage3_q4_tree_1_5_full_dfs
#print axioms TierSixLifts.stage4_lemma41_scale_invariant_q2
#print axioms TierSixLifts.stage4_parity_shift_orbit2_algebra
#print axioms TierSixLifts.stage4_regime1_peels_slicer_and_means
#print axioms TierSixLifts.stage4_regime1_12_mixed_duals_certified
#print axioms TierSixLifts.stage4_regime2_parity_shift_and_peels
#print axioms TierSixLifts.stage4_regime2_phi5_all_25_shifts
#print axioms TierSixLifts.howell_pivot_order_reduction
#print axioms TierSixLifts.stage4_howell_m27_certified
#print axioms TierSixLifts.stage5_peels_slicer_nonmin_and_means
#print axioms TierSixLifts.stage5_howell_m3_certified
#print axioms TierSixLifts.stage6_mersenne_p61_primality_and_bounds
#print axioms TierSixLifts.stage6_mod11_f11_classification
#print axioms TierSixLifts.stage6_shape_coverage_and_gap_audit
#print axioms TierSixLifts.stage6_k64_even_graph_algebra
#print axioms TierSixLifts.oddLcm24_divisible
#print axioms TierSixLifts.enclosures_24term_well_formed
#print axioms TierSixLifts.rankin_monotone_transfer_n6
#print axioms TierSixLifts.certify_tier6_records_k33_to_k48
#print axioms TierSixLifts.certify_tier6_records_k49_to_k64
