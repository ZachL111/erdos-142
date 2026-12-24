import Init

/- Exact finite tests for Shorter lists. No external solver.
Coordinates and coefficients have unit S. Masses have unit 10^13,
with normalization deferred until the last comparison. -/
namespace Shorter

set_option autoImplicit false

inductive Kind where
  | M | W | C
deriving DecidableEq, Repr

open Kind

structure Row where
  kind : Kind
  a : Int
  m : Int
  u : Int
  l : Int
  q : Int
  theta : Int
  alpha : Int
  beta : Int
  y : Int
  z : Int

structure Table where
  S : Int
  small : Bool
  tail : Int
  pair : Int
  b : Int
  rows : List Row
  cuts : List Int

def plus (x : Int) : Int := max x 0

def total (rs : List Row) (f : Row → Int) : Int :=
  rs.foldr (fun r z => r.m * f r + z) 0

namespace Table
variable (p : Table)

def A := p.S * 851 / 500
def a₀ := p.A / 3
def H := 7 * p.A / 6
def P := 3 * p.A / 2
def j₀ := 13 * p.S / 50
def top := 13 * p.S / 20
def n := p.S / 250
def v := if p.small then p.n else 299 * p.S / 2000
def t := if p.small then 100001 * p.S / 100000 else 1993 * p.S / 2000
def e := p.S / 10000000
def sig := p.S / 2 + p.e
def base := 2 * p.A - p.t - p.e
def margin := if p.small then 54 * p.S / 100000 else 166 * p.S / 100000
def mass := p.tail + p.pair + total p.rows (fun _ => 1)
def alpha := total p.rows Row.alpha - p.b * p.S

def rankTest (a : Int) : Bool :=
  decide (2*p.v < a ∧ p.t + 3*p.S/5 + p.v < p.A + a ∧
    214*p.S < 100*(p.A + a) ∧
    199*(4*(p.A + a - p.v) - (2*p.A + p.top)) > 200*(2*p.A + a))

/-- Cross multiplication also checks the supplied derived coefficients. -/
def valid (r : Row) : Bool :=
  let S := p.S
  let a := r.a
  let l := r.l
  let u := r.u
  let th := r.theta
  let X := 2*p.A + a + p.top
  let D := 4*(p.P-p.base)
  let q := r.q
  let num := 5000-q
  let den := 5000*q
  p.rankTest a &&
  decide (r.m > 0 ∧ 46*S ≤ 100*a ∧ a ≤ p.top ∧ a % 2 = 0 ∧
    a ∈ p.cuts ∧ r.alpha > 0) &&
  match r.kind with
  | C => decide (
      u = 0 ∧ q = 0 ∧ l*p.P = 2*a*S ∧
      2*a*S < l*X ∧ 2*l*X < (X+2*a)*S ∧
      th*((X+2*a)*(X-a)*S + 2*a*X*l)*(2*S-l) = l*l*2*a*X*S ∧
      0 < th ∧ 2*th < l ∧ l < S ∧
      r.alpha*S = l*S - (2*S-l)*th ∧ r.beta*p.P = l*p.j₀ ∧
      0 < r.beta*(D-p.j₀) ∧ r.beta*(D-p.j₀) < (S-l)*D ∧
      r.y*S*D = (S+th)*((S-l)*D-r.beta*(D-p.j₀)) ∧
      r.z*l*S = (2*th*S-l*(S+th))*(S-l) ∧ r.z < 0 ∧ 0 < r.y)
  | _ =>
    decide (r.beta = 0 ∧ 0 < u ∧ u < l ∧ l + 2*u < S ∧ a*S < (S-u)*(S-p.v)) &&
    if r.kind = M then
      decide (q = 0 ∧ th = 0 ∧ r.alpha = l+u ∧ r.y = S-l-2*u ∧ r.z = -S)
    else
      decide (2 ≤ q ∧ 0 < num ∧ q*(10000*num+den-num) < 10000*den ∧
        S < q*(l-u) ∧ (den-num)*th = S*num ∧
        3*r.alpha*(den-num) = 3*(l+u)*den-4*S*num ∧
        r.y*S = -(S+th)*(l+2*u) ∧ r.z = S+th)

def E := 3*((p.A + 2*p.e)*p.S - p.sig*p.base) / (2*p.S - 3*p.sig)
def bt := p.t + 3*p.H
def bp := ((3*(p.H-p.n)+2*(p.n+p.a₀+2*p.e))*p.S - 2*p.sig*p.base) /
  (2*(p.S-p.sig))

def points : List Int :=
  [p.base, p.P-p.j₀/4, p.P, p.E, p.bt] ++
    if p.small then [p.P-p.n, p.bp] else []

def g (B : Int) : Int :=
  min (2*p.e + p.sig*(B-p.base)/p.S) (plus (2*B-3*p.A)/3)

def mesh : Bool :=
  let S := p.S
  let v := p.v
  let A := p.A
  let m := p.base
  let w := p.top
  decide (S > 0 ∧ S % 60000000 = 0 ∧ 0 < p.t ∧ p.t < A ∧ A < 2*S ∧
    S-v < p.t) &&
  decide (m > A+w ∧ m > 2*S ∧ 0 < 2*v ∧ 20*v < 3*S ∧ 3*S < 10*(m-p.t) ∧
    2*(w+v) < A ∧ A+w+2*v < 3*S ∧ 3*S < 2*A ∧
    100*(A+2*w+2*v) < 336*S ∧ 168*S < 100*A ∧
    5*w < 4*S ∧ 4*S < 5*(S-v) ∧ 16*S-5*p.t > 20*v ∧
    0 < p.j₀ ∧ p.j₀ < 2*(p.P-m) ∧ 3*(m-p.a₀) > m-p.t ∧
    m < p.P-p.j₀/4 ∧ p.P-p.j₀/4 < p.P ∧ p.P < p.E ∧ p.E < p.bt ∧
    p.E*(2*S-3*p.sig) = 3*((A+2*p.e)*S-p.sig*m)) &&
  (if p.small then decide (p.pair > 0 ∧
    100*(A+p.a₀-p.n) > 214*S ∧ 130*S + 100*p.n < 164*S ∧
    p.P-p.j₀/4 < p.P-p.n ∧ p.P-p.n < p.P ∧ p.E < p.bp ∧ p.bp < p.bt ∧
    2*p.E + 6*(A-p.a₀) < 9*(p.H-p.n) + 6*p.n ∧
    p.bp*(2*(S-p.sig)) = (3*(p.H-p.n)+2*(p.n+p.a₀+2*p.e))*S-2*p.sig*m)
   else decide (p.pair = 0 ∧ S-p.n < p.t)) &&
  p.rankTest p.a₀ &&
  p.points.all (fun B => decide (3*S*p.g B =
    min (3*(2*p.e*S+p.sig*(B-m))) (S*plus (2*B-3*A))))

def environment : Bool :=
  let S := p.S
  let losses := total p.rows (fun r => if r.kind = W then r.theta else 0)
  p.mesh && p.rows.all p.valid &&
  decide (0 ∈ p.cuts ∧ p.top ∈ p.cuts ∧ p.tail > 0 ∧ p.b ≥ 0 ∧
    3*p.b < 4*p.mass ∧ p.alpha > 0 ∧
    2*(p.tail+p.pair)*S - 3*p.b*S - 4*losses > 0) &&
  p.cuts.all (fun s => decide (s % 2 = 0 ∧ s ≤ p.top ∧
    (s = 0 ∨ p.top + 2*p.v < 2*s)))


/-- Here and below all sums use unnormalized masses. -/
def activeAlpha (s : Int) : Int :=
  p.alpha + total p.rows (fun r => if r.a ≤ s ∧ r.kind = M then r.u else 0)

def slopeTests (s : Int) : Bool :=
  let S := p.S
  let gCost := total p.rows (fun r => if s < r.a then
    (S+r.theta)*(S-r.u) else 0)
  let dSlope := total p.rows (fun r => if r.a ≤ s then
    r.y + (if r.kind = M then 0 else r.z) else 0)
  let bSlope := total p.rows (fun r => if s < r.a then
    (6*S+2*r.theta)*S*S - 6*(S+r.theta)*((S-r.u)*p.sig+r.l*S)
    else if r.kind = W then -4*r.theta*S*S else 0)
  decide (3*(p.activeAlpha s)*S > (p.tail+p.pair)*S*S + gCost ∧
    dSlope ≥ 0 ∧ bSlope + S*S*(2*p.tail*S + 4*p.pair*(S-p.sig) - 3*p.b*S) ≥ 0)

def flag (h : Int) (r : Row) : Int :=
  h + r.a/2 - (if r.kind = C then p.S/20000 else 0)

def linear (s : Int) : Int :=
  total p.rows fun r => if r.a ≤ s then r.y else 0

def dip (s d : Int) : Int :=
  let h := p.A + s/2
  p.linear s*d + total p.rows fun r =>
    if r.a ≤ s then
      let over := plus (d - p.flag h r)
      r.z*(if r.kind = M then min h over else over)
    else 0

def atFlag (s d : Int) (r : Row) : Bool :=
  if r.a ≤ s then
    let h := p.A + s/2
    let f := p.flag h r
    let m := p.dip s d
    decide (m ≤ p.dip s f) &&
      if r.kind = M then decide (m ≤ p.dip s (f+h)) else true
  else true

/-- Gain multiplied by the mass normalizer and 6 S^3. -/
def gain (s d B : Int) : Int :=
  let S := p.S
  let h := p.A + s/2
  let g := p.g B
  let U := B - p.a₀ - g
  let D := plus (3*p.A + 3*g - 2*B)
  let ft := max (min (7*p.A) (6*U)) (2*(B-p.t))
  let fp := max (min (7*p.A - 6*p.n) (6*U)) (4*(U-p.n))
  let work := total p.rows fun r =>
    if r.a ≤ s then
      6*h*S*S - (if r.kind = W then
        S*plus (r.theta*(4*B-6*h)-3*(S+r.theta)*r.a) else 0)
    else
      let price := r.a*S + (S-r.u)*g + plus (r.l*B-2*r.a*S)
      let bonus := r.beta*plus (2*p.P-2*B-p.j₀/2)
      6*B*S*S + 2*r.theta*B*S - 6*(S+r.theta)*(price-bonus)
  work + 6*S*(p.dip s d + p.activeAlpha s*D) +
    S*S*(3*p.b*(3*p.t-B) - 12*p.mass*p.t + p.tail*ft + p.pair*fp)

def mainTest (s d : Int) : Bool :=
  p.slopeTests s && decide (d ≥ 0 ∧ p.dip s d ≤ 0) &&
  p.points.all fun B => decide (p.gain s d B > 6*p.mass*p.S*p.S*p.margin)

def Pass (s : Int) : Prop :=
  ∃ d : Int, p.mainTest s d = true ∧ p.rows.all (p.atFlag s d) = true

theorem splitRows (xs : List Row) (q : Row → Bool)
    (a : (xs.take 6).all q = true) (b : (xs.drop 6).all q = true) :
    xs.all q = true := by
  have h : (xs.take 6 ++ xs.drop 6).all q = true := by
    rw [List.all_append, a, b]
    rfl
  rw [List.take_append_drop] at h
  exact h

#print axioms splitRows

theorem consPass {p : Table} {s : Int} {xs : List Int}
    (a : p.Pass s) (b : ∀ x ∈ xs, p.Pass x) :
    ∀ x ∈ s :: xs, p.Pass x := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact h.symm ▸ a
  · exact b x h

#print axioms consPass

end Table
end Shorter
