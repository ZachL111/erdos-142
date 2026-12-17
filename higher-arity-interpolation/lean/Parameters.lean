import Init
/-!
Rational certificates for the two columns of the paper.
The tests reduce inside the Lean kernel. The definitions use exact Rat
arithmetic. Each denominator used below is positive on the two inputs.
-/
namespace HigherArity

structure Params where
  A : Rat
  nu : Rat
  t : Rat
  c : Rat
  s : Rat
  b : Rat
  sig : Rat
  cap : Rat
  p : Rat
  d₁ : Rat
  d₂ : Rat
  w₀ : Rat
  w₁ : Rat
  w₂ : Rat
  l : Rat
  f : Rat
  x₁ : Rat
  l₁ : Rat
  x₂ : Rat
  l₂ : Rat

def mainRow : Params :=
  ⟨1.73183, 0.1340855, 1.1340865, 1.8659165, 0.536385, 2.42212,
   0.46408, 0.13409, 0.38722, 1.23, 3.85, 0.1715, 0.6551, 0.1734,
   0.44290, 0.418, 0.7558, 0.62408, 0.8162, 1.1792⟩

def conservative : Params :=
  ⟨1.73186, 0.1340705, 1.1340715, 1.8659315, 0.536312, 2.42220,
   0.46408, 0.13408, 0.38725, 1.66, 3.66, 0.2140, 0.6120, 0.1740,
   0.44283, 0.403, 0.8184, 0.67575, 0.6942, 0.9877⟩

def margin : Rat := 1/100000
def target (d : Params) : Rat := 2*d.t/(3-d.c)
def mu (d : Params) : Rat := (2-d.c)/(3-d.c)
def avg (d : Params) (x y : Rat) : Rat := d.p*x+(1-d.p)*y
def K (d : Params) : Rat := d.w₀+d.w₁*d.s/d.x₁+d.w₂*d.s/d.x₂
def lam₁ (d : Params) : Rat :=
  2*(1-K d)+d.w₀*d.l+d.w₁*d.s*d.l₁/d.x₁+d.w₂*d.s*d.l₂/d.x₂
def lam₂ (d : Params) (B : Rat) : Rat := min d.l (max d.f (2*d.s/B))
def gamma₁ (d : Params) : Rat := 3*(1-K d)+d.w₂*d.s*d.c*d.l₂/d.x₂

def rangeChecks (d : Params) : Bool :=
  let e : Rat := 0.3
  decide (
    1 < d.t ∧ d.t < d.A ∧ d.A < 2 ∧ 3-d.t < d.c ∧ d.c ≤ 2 ∧
    2 < d.b ∧ d.b < (d.c*d.A-d.t)/(d.c-1) ∧
    0 ≤ d.nu ∧ d.nu < d.s ∧ d.s+d.nu < 1 ∧ (d.A+d.s)/2+d.nu < d.A ∧
    d.nu < d.cap ∧ d.cap < (d.b-d.t)/d.c ∧
    (d.c-1)/d.c < d.sig ∧ d.sig < 2/3 ∧ 2*d.nu < e ∧
    e < d.b-d.t ∧ d.t+2*e+d.nu < d.A+d.s ∧
    0 < d.d₁ ∧ d.d₁ < d.d₂ ∧ 0 < d.p ∧ d.p < 1 ∧
    0 < d.w₀ ∧ 0 < d.w₁ ∧ 0 < d.w₂ ∧ d.w₀+d.w₁+d.w₂ = 1 ∧
    0 < d.f ∧ d.f ≤ d.l ∧ d.l ≤ 1 ∧ 0 < d.l₁ ∧ d.l₁ ≤ 1 ∧
    d.s < min d.x₁ d.x₂ ∧ max d.x₁ d.x₂ + d.nu < 1 ∧
    0 < d.l₂ ∧ d.l₂ < min 2 (d.b/d.t) ∧
    0 < 2*d.x₂-d.l₂*d.t-max 2 (d.c*d.l₂)*d.nu)

def signs (d : Params) : Bool :=
  decide (0 < K d ∧ K d < 1 ∧ 0 ≤ gamma₁ d ∧
    gamma₁ d ≤ lam₁ d ∧ lam₁ d < 1 ∧ lam₂ d d.b < 1 ∧
    2*mu d < min (lam₁ d + K d - 1) d.f)

def contacts (d : Params) : Bool :=
  let R : Rat := 1.73
  let tc : Rat := 1.54
  let v := d.t
  let delta := d.nu + 0.0001
  let c₀ : Rat := 2.000001
  let z : Rat := 1-c₀/10000000
  decide (1-d.A/2 < d.nu ∧ d.nu < 1/2 ∧ R < d.A ∧ R+d.nu < 2 ∧
    1.000001 < v ∧ v < tc ∧ 1+2*d.nu < tc ∧ 1+d.nu < v ∧
    d.nu < delta ∧ v+4*delta < R ∧ v+delta < tc-2*d.nu ∧
    v+delta < 1.32 ∧ 1.32 < tc-d.nu ∧ 3*z > c₀ ∧
    c₀+0.00000024 < (3-(3-d.c)*1.000001/v)*z ∧
    c₀+0.00000124 < (3-(3-d.c)/v)*z)

def highAt (d : Params) (u : Rat) (left : Bool) : Rat :=
  let xi := d.A+d.s
  let term := fun (D C G : Rat) =>
    C*(xi+u) + if u < D ∨ (left ∧ u = D) then xi-d.s/2-(C+G)*u else 0
  avg d (term d.d₁ (1-lam₁ d) (gamma₁ d)) (term d.d₂ (1-lam₂ d d.b) 0)

def high (d : Params) : Bool :=
  let h := target d + margin
  decide (h < d.A+d.s/2 ∧ h < highAt d d.d₁ true ∧ h < highAt d d.d₁ false ∧
          h < highAt d d.d₂ true ∧ h < highAt d d.d₂ false)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem main_ranges : rangeChecks mainRow = true ∧
    1 < mainRow.l₂ ∧ 2 < mainRow.c*mainRow.l₂ := by decide +kernel
theorem conservative_ranges : rangeChecks conservative = true ∧
    conservative.l₂ < 1 ∧ conservative.c*conservative.l₂ < 2 := by decide +kernel
theorem main_signs : signs mainRow = true := by decide +kernel
theorem conservative_signs : signs conservative = true := by decide +kernel
theorem main_contacts : contacts mainRow = true := by decide +kernel
theorem conservative_contacts : contacts conservative = true := by decide +kernel
theorem main_high : high mainRow = true := by decide +kernel
theorem conservative_high : high conservative = true := by decide +kernel

#print axioms main_ranges
#print axioms conservative_ranges
#print axioms main_signs
#print axioms conservative_signs
#print axioms main_contacts
#print axioms conservative_contacts
#print axioms main_high
#print axioms conservative_high
end HigherArity

namespace HigherArity
/-!
An independent form of the edge check. On each edge use y=(B-left)/(right-left)
and evaluate B times the surplus at y=0,1/2,1. A quadratic is uniquely
determined by these three values. The code checks the signs for the endpoint
and vertex tests. The reduction to these finitely many tests is in the paper.
-/

def bound (d : Params) (B : Rat) : Rat := d.cap+d.sig*(B-d.b)
def tau (d : Params) (B : Rat) : Rat :=
  avg d (d.w₀*max 0 (d.l*B-2*d.s)+d.w₁*d.s/d.x₁*max 0 (d.l₁*B-2*d.x₁))
        (max 0 (d.f*B-2*d.s))
def alpha (d : Params) (B : Rat) : Rat :=
  avg d (lam₁ d+K d-1) (lam₂ d B) - 2*mu d
def surplus (d : Params) (B g : Rat) : Rat :=
  B*(B-d.s-avg d (K d) 1*g-tau d B+alpha d B*max 0 (3*d.A+3*g-2*B)
    -target d-margin)

def quadratic (P Q R : Rat) : Bool :=
  let a := 2*(P+R-2*Q)
  let b := R-P-a
  decide (0 < P ∧ 0 < R ∧
    (a ≤ 0 ∨ 0 ≤ b ∨ 2*a+b ≤ 0 ∨ b*b < 4*a*P))

def segment (d : Params) (l r : Rat) : Bool :=
  let m := (l+r)/2
  let checkEdge := fun (g : Rat → Rat) =>
    quadratic (surplus d l (g l)) (surplus d m (g m)) (surplus d r (g r))
  let kink := fun (x : Rat) => 2*x/3-d.A
  let checkKink :=
    if 0 ≤ kink m ∧ kink m ≤ bound d m then
      decide (0 ≤ kink l ∧ kink l ≤ bound d l ∧
              0 ≤ kink r ∧ kink r ≤ bound d r) && checkEdge kink
    else
      decide (kink r ≤ 0 ∨ bound d l ≤ kink l)
  decide (0 < l ∧ l < r) && checkEdge (fun _ => 0) && checkEdge (bound d) && checkKink

def cutCap (d : Params) : Rat := 2*d.s/d.l
def cutFloor (d : Params) : Rat := 2*d.s/d.f
def cutChord (d : Params) : Rat := 2*d.x₁/d.l₁
def cutZero (d : Params) : Rat := 3*d.A/2
def cutUpper (d : Params) : Rat := (d.A+d.cap-d.sig*d.b)/(2/3-d.sig)

def tail (d : Params) : Bool :=
  let slope := 1 - avg d (K d) 1*d.sig-avg d (d.w₀*d.l+d.w₁*d.s/d.x₁*d.l₁) d.f
  decide (0.18 < slope ∧ target d+margin < 6-d.s-avg d (K d) 1*bound d 6-tau d 6)

def mainEdges (d : Params) : Bool :=
  segment d d.b (cutChord d) &&
  segment d (cutChord d) (cutCap d) &&
  segment d (cutCap d) (cutFloor d) &&
  segment d (cutFloor d) (cutZero d) &&
  segment d (cutZero d) (cutUpper d) &&
  segment d (cutUpper d) 6 && tail d

def conservativeEdges (d : Params) : Bool :=
  decide (cutChord d < d.b) &&
  segment d d.b (cutCap d) &&
  segment d (cutCap d) (cutZero d) &&
  segment d (cutZero d) (cutFloor d) &&
  segment d (cutFloor d) (cutUpper d) &&
  segment d (cutUpper d) 6 && tail d

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem main_low : mainEdges mainRow = true := by decide +kernel
theorem conservative_low : conservativeEdges conservative = true := by decide +kernel
theorem control : quadratic 3 (-1) 3 = false := by decide +kernel

#print axioms main_low
#print axioms conservative_low
#print axioms control
end HigherArity
