import Init

/- The rational data in each column use one positive unit denominator.
The raw test masses, including both special coefficients, also use it.
Normalization is deferred to the final coefficient comparisons. -/

namespace Projected

set_option autoImplicit false

inductive Kind where
  | C | Z | T | O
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

def A : Int := 1657 * p.unit / 1000
def P : Int := 3 * p.A / 2
def base : Int := 2 * p.A - p.t - p.unit / 10000000
def cap : Int := max 0 (3 * p.A - 2 * p.base)
def first : Int := 43 * p.unit / 100

/-- Return, contact, interpolation, center and pair budgets. -/
def grid (prev n t : Int) : Bool :=
  let U := p.unit
  let a := p.first
  let S := p.top
  let A := p.A
  let m := p.n
  decide (0 < U ∧ U % 10000000 = 0 ∧
    1000*m = n*U ∧ 100000*p.t = t*U ∧
    0 ≤ prev ∧ prev < n ∧ n ≤ 34 ∧ t+100*prev > 100000 ∧
    200*m < 35*U ∧ 35*U < 100*(p.base-p.t) ∧
    130*U + 100*m < 164*U ∧ 164*U < 100*A ∧
    a < S ∧ a-m > p.cap ∧ S+m < U ∧ 2*(S+m) < A ∧
    2*A-p.t-2*m > 2*max U (max p.t (S+m)) ∧
    10*(p.t+m)+7*U < 10*(A+a) ∧
    A+S+2*m < 3*U ∧ 500*(A+2*(S+m)) < 1654*U ∧
    1654*U < 1000*A ∧ 100*A < 192*U ∧ 192*U < 100*(A+a) ∧
    A-S > 11*m ∧ 4*a-S > 6*m ∧
    2*A+S+U/200+4*m < 6*U) &&
    (p.cuts.head? == some a) && (p.cuts.getLast? == some S) &&
    ordered 0 p.cuts

def empirical (a : Int) : Bool :=
  let U := p.unit
  let S := p.top
  let A := p.A
  let n := p.n
  let t := p.t
  let xi := A+a-n
  let R := xi-n
  let b := A+a-U
  let u := A-t+a-2*n
  let j := t-a+2*n
  decide (1000*xi > 2055*U ∧ a-n > p.cap ∧ 2*R > 2*A+S ∧
    R < 2*(xi-S) ∧ 2*xi-R-2*n > max (xi-a) b ∧ 0 < max (xi-a) b ∧
    xi-S > b ∧ 2*n < U ∧ 2*a > 4*n+S ∧
    t < u ∧ a+n < u ∧ u < A ∧ j > S-a ∧ 2*A-t-a-3*n > 2*j)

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
  | .C => p.cuts.contains q.a && decide (q.second = 0) && p.projected q
  | .T => p.cuts.contains q.a && decide (q.second = 0) && p.empirical q.a
  | .Z => p.cuts.contains q.a && p.cuts.contains q.second &&
            decide (p.unit < 2*q.a ∧ q.a < q.second)
  | .O => decide (q.a = 0 ∧ q.second = 0)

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
    | .T => 0
    | .O => 3*U*U
  let K := p.sum fun q => if q.kind == .C then 6*U*q.y else 0
  let Y := K + p.sum fun q => if q.kind == .O then 3*U*U else 0
  let T := p.sum fun q => if q.kind == .T then 2*U*U else 0
  decide (0 < M ∧ 0 < p.b ∧ 3*p.b < 4*M ∧ p.s < 0 ∧
    L*M < 25000*(V+L*(p.s-p.b)) ∧
    L*M < 25000*(K-L*p.s) ∧ L*M < 25000*(Y-L*p.s) ∧
    L*M < 25000*(T-3*U*U*p.b))

def Pass (prev n t : Int) : Prop :=
  p.grid prev n t = true ∧ p.rows.all p.valid = true ∧ p.coefficients = true

theorem assemble {x y z : Int} (grid : p.grid x y z = true)
    (rows : p.rows.all p.valid = true) (coeffs : p.coefficients = true) :
    p.Pass x y z := ⟨grid, rows, coeffs⟩

#print axioms assemble

end Column

/-- The last branch, with 30000000 as the common denominator. -/
theorem ninth :
    let U : Int := 30000000
    let A := 1657*U/1000
    let a := A/3
    let n := 172*U/1000
    let t := 96605*U/100000
    let base := 2*A-t-U/10000000
    3*a = A ∧ t+34*U/1000 > U ∧ n > 34*U/1000 ∧
    200*n < 35*U ∧ 35*U < 100*(base-t) ∧
    2*n < a ∧ a-n > max 0 (3*A-2*base) ∧ a+n < U ∧
    A+a+2*n < 3*U ∧ 130*U+100*n < 164*U ∧ 164*U < 100*A ∧
    205*U < 100*(A+a) ∧ 1000*(7*A-12*t) > 6*U := by
  decide +kernel

#print axioms ninth

/-- The piecewise linear lower bound giving the price 7A/6.
The variables can be arbitrary integers on one common scale. -/
theorem ninth_floor (A B g : Int) (hg : 0 ≤ g) :
    2*(B-g+max (3*A+3*g-2*B) 0) ≥ 3*A := by
  omega

#print axioms ninth_floor

theorem cap_bound (A B g b : Int) (hb : b ≤ B) (hg : 2*g ≤ B-b) :
    max (3*A+3*g-2*B) 0 ≤ max 0 (3*A-2*b) := by
  omega

#print axioms cap_bound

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

end Projected
