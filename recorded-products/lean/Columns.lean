import Init

/- The rational data in each column use one positive unit denominator.
The raw test masses, including both special coefficients, also use it.
Normalization is deferred to the final coefficient comparisons. -/

namespace Sampling

set_option autoImplicit false

inductive Kind where
  | C | Z | T | O | R
deriving DecidableEq

structure Row where
  kind : Kind
  a : Int
  second : Int
  weight : Int
  lam : Int
  r : Int
  theta : Int
  y : Int
  rise : Int

structure Column where
  unit : Int
  n : Int
  t : Int
  top : Int
  cuts : List Int
  b : Int
  s : Int
  rows : List Row

namespace Column

def ordered (start : Int) : List Int → Bool
  | [] => true
  | x :: xs => decide (start < x) && ordered x xs

variable (p : Column)

def A : Int := 1637 * p.unit / 1000
def P : Int := 3 * p.A / 2
def base : Int := 2 * p.A - p.t - p.unit / 10000000
def cap : Int := max 0 (3 * p.A - 2 * p.base)
def first : Int := 378 * p.unit / 1000

/-- Common budgets and positive cut range. -/
def grid (prev n t : Int) : Bool :=
  let U := p.unit
  let a := p.first
  let S := p.top
  let A := p.A
  let m := p.n
  decide (0 < U ∧ U % 10000000 = 0 ∧
    1000*m = n*U ∧ 100000*p.t = t*U ∧
    0 ≤ prev ∧ prev < n ∧ n ≤ 46 ∧ t+100*prev > 100000 ∧
    200*m < 30*U ∧ 30*U < 100*(p.base-p.t) ∧
    130*U + 100*m < 160*U ∧ 160*U < 100*A ∧
    8*m < a ∧ a < S ∧ S+m < U ∧
    2*A-p.t-2*m > 2*max U (max p.t (S+m)) ∧
    5000*(2*A-p.t-2*m) > 10909*U ∧
    10*(p.t+m)+6*U < 10*(A+a) ∧
    A+S+2*m < 3*U ∧ 5000*(A+2*(S+m)) ≤ 18055*U ∧
    100*A < 192*U ∧ 192*U < 100*(A+a) ∧
    A-S > 8*m ∧ 4*a-S > 6*m) &&
    (p.cuts.head? == some a) && (p.cuts.getLast? == some S) &&
    ordered 0 p.cuts

def traceTest (a : Int) : Bool :=
  decide (47*p.unit ≤ 100*a ∧
    199*(2*p.A+4*a-p.top-4*p.n) > 200*(2*p.A+a))

/-- A T row stores gamma in second, beta/(1+beta) in lam and w_0 in r. -/
def empirical (q : Row) : Bool :=
  let U := p.unit
  let S := p.top
  let A := p.A
  let n := p.n
  let t := p.t
  let a := q.a
  let m := q.second
  let xi := A+a-n
  let R := xi-n
  let rp := a-U/1000
  let x := U*a+(U-m)*(A-t-2*n)
  let u := q.r
  decide (200*U ≤ 1000*m ∧ 1000*m ≤ 285*U ∧
    0 < rp ∧ 100*rp < 58*U ∧
    1000*xi > 2012*U ∧ S < xi ∧ a-n > p.cap ∧
    m*(R-rp) < U*(a-n) ∧ (2*U-m)*(xi-8*n) > 3*m*rp ∧
    (U-m)*(a-n) > m*n ∧ m*(2*A+a+S) < 2*U*R ∧
    q.lam*(3*U-m) = U*(2*U-m) ∧
    u*U ≤ x ∧ m*u ≤ a*U ∧ (u*U = x ∨ m*u = a*U) ∧
    a+n < u ∧ u < A ∧ S-a < A-u ∧ A < p.base)

/-- The formula for theta is cleared with the factor 2r.
All products here are exact, including those for the negative slope. -/
def projected (q : Row) : Bool :=
  let U := p.unit
  let a := q.a
  let r := q.r
  let l := q.lam
  let th := q.theta
  let w := 2*r*r+U*r-U*U+2*r*l
  let gain := U*l-(2*U-l)*th
  decide (0 < a ∧ 0 < l ∧ l < U ∧ 0 < r ∧ 0 < th ∧ 0 < w ∧
    l*p.P = 2*(a-p.n)*U ∧ 2*r*a = (2*p.A+a+p.top)*U ∧
    th*w*(2*U-l) = 2*r*l*l*U ∧
    U*q.y = (U+th)*(U-l) ∧
    l*U*q.rise = (2*th*U-l*(U+th))*(U-l) ∧
    U*U < r*l ∧ 2*r*l < (U+r)*U ∧
    2*p.A+a+p.top+4*p.n < 6*U ∧
    0 < gain ∧ gain < U*U ∧ q.rise < 0 ∧ 0 < q.y+q.rise ∧ 2*th < l)

def valid (q : Row) : Bool :=
  decide (0 < q.weight) &&
  match q.kind with
  | .C => p.cuts.contains q.a && decide (q.second = 0) &&
            p.traceTest q.a && p.projected q
  | .T => p.cuts.contains q.a && p.empirical q
  | .Z => p.cuts.contains q.a && p.cuts.contains q.second &&
            decide (p.unit < 2*q.a ∧ q.a < q.second) && p.traceTest q.a
  | .O => decide (q.a = 0 ∧ q.second = 0)
  | .R => p.cuts.contains q.a && decide (q.second = 0)

def sum (f : Row → Int) : Int :=
  p.rows.foldr (fun q acc => q.weight * f q + acc) 0

/-- All coefficient numerators have common denominator
6 times the squared unit times the unnormalized test mass. -/
def coefficients : Bool :=
  let U := p.unit
  let L := 6*U*U
  let M := p.sum (fun _ => 1)
  let V := p.sum fun q =>
    match q.kind with
    | .C => 6*(U*q.lam-(2*U-q.lam)*q.theta)
    | .Z => L
    | .T => 6*U*q.second
    | .O => L
    | .R => 12*U*q.a
  let K := p.sum fun q => if q.kind == .C then 6*U*q.y else 0
  let Y := K + p.sum fun q => if q.kind == .R then 6*U*(U-2*q.a) else 0
  let O := p.sum fun q =>
    match q.kind with
    | .T => 3*U*q.lam
    | .R => 4*U*U
    | _ => 0
  decide (0 < M ∧ 0 < p.b ∧ 3*p.b < 4*M ∧ p.s < 0 ∧
    L*M < 25000*(V+L*(p.s-p.b)) ∧
    L*M < 25000*(K-L*p.s) ∧ L*M < 25000*(Y-L*p.s) ∧
    L*M < 25000*(O-3*U*U*p.b))

def Pass (prev n t : Int) : Prop :=
  p.grid prev n t = true ∧ p.rows.all p.valid = true ∧ p.coefficients = true

theorem assemble {x y z : Int} (grid : p.grid x y z = true)
    (rows : p.rows.all p.valid = true) (coeffs : p.coefficients = true) :
    p.Pass x y z := ⟨grid, rows, coeffs⟩

#print axioms assemble

end Column

/-- The last branch, with 30000000 as the common denominator. -/
theorem seventh :
    let U : Int := 30000000
    let A := 1637*U/1000
    let a := A/3
    let n := 182*U/1000
    let t := 95455*U/100000
    let base := 2*A-t-U/10000000
    3*a = A ∧ t+46*U/1000 > U ∧ n > 46*U/1000 ∧
    2*n+A > 2*U ∧ 2*n < U ∧ 162*U < 100*A ∧ 162*U+100*n < 200*U ∧
    1185*U < 1220*U ∧ 122*U+200*n < 160*U ∧
    200*n < 37*U ∧ 37*U < 100*(base-t) ∧
    100*(t+n)+74*U < 100*(A+a) ∧
    2*n < a ∧ a-n > max 0 (3*A-2*base) ∧ a+n < U ∧
    A+a+2*n < 3*U ∧ 130*U+100*n < 160*U ∧ 160*U < 100*A ∧
    205*U < 100*(A+a) ∧ 10000*(7*A-12*t) > 42*U := by
  decide +kernel

#print axioms seventh

/-- The piecewise linear lower bound giving the price 7A/6.
The variables can be arbitrary integers on one common scale. -/
theorem seventh_floor (A B g : Int) (hg : 0 ≤ g) :
    2*(B-g+max (3*A+3*g-2*B) 0) ≥ 3*A := by
  omega

#print axioms seventh_floor

theorem cap_bound (A B g b : Int) (hb : b ≤ B) (hg : 2*g ≤ B-b) :
    max (3*A+3*g-2*B) 0 ≤ max 0 (3*A-2*b) := by
  omega

#print axioms cap_bound

/-- A negative multiple of a hinge is the minimum of two lines. -/
theorem hinge (s d x : Int) (hs : s ≤ 0) :
    s * max (d-x) 0 = min 0 (s*d-s*x) := by
  rw [← Int.mul_sub]
  by_cases h : d-x ≤ 0
  · have h' := Int.mul_nonneg_of_nonpos_of_nonpos hs h
    rw [show max (d-x) 0 = 0 by omega, Int.mul_zero]
    omega
  · have hn : 0 ≤ d-x := by omega
    have h' := Int.mul_nonpos_of_nonpos_of_nonneg hs hn
    rw [show max (d-x) 0 = d-x by omega]
    omega

#print axioms hinge

structure Credit where
  price : Int
  weight : Int
  used : Int

def validCredit (q : Credit) : Prop := 0 ≤ q.used ∧ q.used ≤ q.weight

def cost (f : Credit → Int) (xs : List Credit) : Int :=
  xs.foldr (fun q a => f q + a) 0

/-- Any feasible allocation of the predictor slope gives a lower bound,
even if the prices have either sign. -/
theorem allocation (xs : List Credit) (d slope : Int)
    (hd : 0 ≤ d) (h : ∀ q ∈ xs, validCredit q)
    (cap : cost Credit.used xs ≤ slope) :
    cost (fun q => q.used*q.price) xs ≤
      slope*d + cost (fun q => q.weight*max (q.price-d) 0) xs := by
  have step :
      cost (fun q => q.used*q.price) xs ≤
      cost Credit.used xs*d + cost (fun q => q.weight*max (q.price-d) 0) xs := by
    clear cap
    induction xs with
    | nil => simp only [cost, List.foldr, Int.zero_mul, Int.add_zero, Int.le_refl]
    | cons q xs ih =>
      obtain ⟨a, b⟩ := h q (by simp)
      have l := ih (by intro x hx; exact h x (by simp [hx]))
      have s := Int.mul_le_mul_of_nonneg_left (show q.price-d ≤ max (q.price-d) 0 by omega) a
      have t := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ max (q.price-d) 0 by omega)
      simp only [cost, List.foldr, Int.add_mul] at l ⊢
      rw [Int.mul_sub] at s
      omega
  exact Int.le_trans step (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right cap hd) _)

#print axioms allocation

/-- The budget calculation after adding the signed balance.
P and O are the active and omitted price sums with the common
normalizer m still present. tA,tK are the threshold times the
respective counts. BA,BK are sums of sizes in logarithmic units.
The balance error has its actual sign. -/
theorem budget (m b s av ay az P O V Y Z D d tA tK BA BK F err : Int)
    (hV : D ≤ V) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (ha : 0 ≤ av+s-b) (hy : 0 ≤ ay-s) (hz : 0 ≤ az-s)
    (hF : 0 ≤ F) (hb : 3*b ≤ 4*m)
    (hid : (3*tA-BA)+(3*tK-BK) = 2*V+3*F)
    (cost : P + O + av*V + ay*Y + az*Z ≤ 2*(m*(tA+tK-F)) + err) :
    (2*P + 2*((av+s-b)*D) - 2*(s*d) + b*(3*tA-BA) - 4*(m*tA)) +
    (2*O + b*(3*tK-BK) - 4*(m*tK)) ≤
      2*(err+s*(V-Y-Z-d)) := by
  have hv := Int.mul_le_mul_of_nonneg_left hV ha
  have yi := Int.mul_nonneg hy hY
  have zi := Int.mul_nonneg hz hZ
  have fi := Int.mul_le_mul_of_nonneg_right hb hF
  have split : b*(3*tA-BA)+b*(3*tK-BK) = 2*(b*V)+3*(b*F) := by
    rw [← Int.mul_add, hid, Int.mul_add, Int.mul_left_comm b 2, Int.mul_left_comm b 3]
  simp only [Int.sub_mul, Int.add_mul] at hv yi zi
  simp only [Int.mul_assoc] at fi
  rw [Int.mul_sub, Int.mul_add] at cost
  rw [Int.sub_mul, Int.add_mul]
  rw [Int.mul_sub s, Int.mul_sub s, Int.mul_sub s]
  omega

#print axioms budget

end Sampling
