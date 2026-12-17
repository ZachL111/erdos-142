import Init

/-!
Algebra of double compression. Inputs are formal exponents in a
linearly ordered commutative ring. All denominators are cleared.
-/

open Std Lean.Grind
namespace DoubleCompression
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/- u, n, z and j denote log U, log N, log Z and T_J. The sampled
   moment cost is q = sh/2, and B denotes one eighth of the logarithm
   of the rank cutoff. The common squared price convention subtracts
   the gain from 2T. -/

/-- Restoring the original alphabet after the residual estimate. -/
theorem residual_price {u n z j q B l T X D : R}
    (hU : u ≤ T-j) (hl : l ≤ 1) :
    2*(u-n-z)+z+(1-l)*(n+z+q)+l*(n+z-u+T-X+q-B)
      +(1-l)*j+D ≤ 2*T-(n-q+j-D+l*X+l*B) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hU (show 0 ≤ 2-l by grind)
  grind

/-- The failure labels introduce no remaining z cost in the cross term. -/
theorem cross_price {u n z j q B l T X D a : R}
    (hU : u ≤ T-j) (hl : l ≤ 1) :
    2*(u-n-z)+(z+q+7*B)+(n+z-u)+(1-l)*j+D
      +(1-l)*u+l*(T-X-a) ≤ 2*T-(n-q+j-D+l*X+l*a-7*B) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hU (show 0 ≤ 2-l by grind)
  grind

/-- Gram entry and Hilbert-Schmidt bounds for the right projection. -/
theorem right_projection {u j T X D l a : R}
    (hU : u ≤ T-j) (hl : l ≤ 1) :
    (1-l)*j+D+(1-l)*(u-T+X+2*a)+l*a ≤ D+(1-l)*X+(2-l)*a := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hU (show 0 ≤ 1-l by grind)
  grind

/-- Three times the squared product estimate, including the row
    degree loss d and the saving from the Gram bound. -/
theorem product_price {u j T X D d l a low : R}
    (hU : u ≤ T-j) (bound : low ≤ D+(1-l)*X+(2-l)*a) :
    3*(T-X)+u+2*d+3*low ≤
    6*T-(2*T+j-3*D+3*l*X-2*d-3*(2-l)*a) := by
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The rank choice equalizes the two sampled prices. -/
theorem rank_balance {l a B m : R} (rank : (7+l)*B = l*a) :
    m+l*B = m+l*a-7*B := by
  grind

/-- The weight theta is given by l²/((7+l)(2-l)). -/
theorem price_ratio {l a B theta : R} (hl : 0 ≤ l)
    (rank : (7+l)*B = l*a)
    (weight : (7+l)*(2-l)*theta = l*l) :
    l*B = theta*((2-l)*a) := by
  have eq : (7+l)*(l*B) = (7+l)*(theta*((2-l)*a)) := by
    have h₁ : l*((7+l)*B) = l*(l*a) := by rw [rank]
    have h₂ : ((7+l)*(2-l)*theta)*a = (l*l)*a := by rw [weight]
    grind
  have hp : 0 < 7+l := by grind
  by_cases h : l*B < theta*((2-l)*a)
  · have := OrderedRing.mul_lt_mul_of_pos_left h hp
    grind
  · by_cases h' : theta*((2-l)*a) < l*B
    · have := OrderedRing.mul_lt_mul_of_pos_left h' hp
      grind
    · grind

/-- At a positive intersection the common price is the desired
    weighted mean. The symbol m includes the edge deficit saving. -/
theorem paid_intersection {l a B m p theta : R} (hl : 0 ≤ l)
    (rank : (7+l)*B = l*a)
    (weight : (7+l)*(2-l)*theta = l*l)
    (meet : p-m = (2-l)*a+l*B) :
    m+l*B = p-(2-l)*a ∧ (1+theta)*(m+l*B) = m+theta*p := by
  have ratio := price_ratio hl rank weight
  have hm : theta*(p-m) = theta*((2-l)*a+l*B) := by rw [meet]
  grind

/-- If the product intercept is smaller the ordinary price suffices. -/
theorem ordinary_case {m p theta : R} (ht : 0 ≤ theta) (hp : p ≤ m) :
    m+theta*p ≤ (1+theta)*m := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hp ht
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Simplification of the coefficient on the coverage deficit. -/
theorem deficit_coefficient {l theta : R}
    (weight : (7+l)*(2-l)*theta = l*l) :
    (7+l)*(l+(l-2)*theta) = 7*l := by
  grind

/-- The entropy reduction with all terms tripled. The variables X and d
    now denote averages. Here m is the average mixed price without the
    edge deficit term, and y is the average of T_J - 3D. -/
theorem averaged_price {T H z X d m y l theta : R}
    (ht : 0 ≤ theta) (edge : X = T-H) (degree : d ≤ X)
    (combined : 3*m+theta*y+3*(1+theta)*l*X+2*theta*(T-d)
      ≤ 3*(1+theta)*(2*T-H-z)) :
    3*m+theta*y+3*(l+(l-2)*theta)*(T-3*z)
      +(3*(1-l)+(5-3*l)*theta)*(H-3*z) ≤ 6*(z+(T-3*z)) := by
  rw [edge] at degree combined
  have := OrderedRing.mul_le_mul_of_nonneg_left degree ht
  grind

theorem entropy_surplus {l theta H z : R}
    (hl : l ≤ 1) (ht : 0 ≤ theta) (hh : 3*z ≤ H) :
    0 ≤ (3*(1-l)+(5-3*l)*theta)*(H-3*z) := by
  have h := OrderedRing.mul_nonneg (show 0 ≤ 5-3*l by grind) ht
  exact OrderedRing.mul_nonneg (by grind) (by grind)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Collection of the three low gains, multiplied by three to
    eliminate the fraction in the product contribution. -/
theorem collect_low {B s g D P Q w y c k a u p l theta cov : R}
    (weights : w+y+c = 1) :
    3*w*(B-s-k*g+a*D-(1-p)*l*P)
    +3*y*(B-s-g+u*D-u*Q)
    +c*(3*(B-s-g+cov*D-l*P)+theta*(B-3*s-3*g-3*l*P)) =
    (3+c*theta)*B-3*(1+c*theta)*s-3*(w*k+y+c*(1+theta))*g
    +3*(w*a+y*u+c*cov)*D-3*(w*(1-p)+c*(1+theta))*l*P-3*y*u*Q := by
  have hw : (w+y+c)*(B-s) = B-s := by rw [weights]; grind
  grind

#print axioms residual_price
#print axioms cross_price
#print axioms right_projection
#print axioms product_price
#print axioms rank_balance
#print axioms price_ratio
#print axioms paid_intersection
#print axioms ordinary_case
#print axioms deficit_coefficient
#print axioms averaged_price
#print axioms entropy_surplus
#print axioms collect_low
end DoubleCompression
