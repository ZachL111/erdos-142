import Init

namespace SymmetricQuadraticLift

/-! Integer certificates for the separation of circle quadratics.
The paper proves that each listed constraint is necessary. -/

theorem forbidden (a b c d e : Int)
    (h0123 : -5 ≤ (4*a) ∧ (4*a) ≤ 5)
    (h1234 : -5 ≤ -3*(4*a) + (4*b+2) ∧ -3*(4*a) + (4*b+2) ≤ 5)
    (h2345 : -5 ≤ 3*(4*a) - 3*(4*b+2) + (4*c) ∧ 3*(4*a) - 3*(4*b+2) + (4*c) ≤ 5)
    (h0146 : -13 ≤ -5*(4*b+2) + 2*(4*d) ∧ -5*(4*b+2) + 2*(4*d) ≤ 13)
    (h0246 : -5 ≤ -3*(4*b+2) + (4*d) ∧ -3*(4*b+2) + (4*d) ≤ 5)
    (h0356 : -13 ≤ 5*(4*a) - 9*(4*c) + 5*(4*d) ∧ 5*(4*a) - 9*(4*c) + 5*(4*d) ≤ 13)
    (h3456 : -5 ≤ -(4*a) + 3*(4*b+2) - 3*(4*c) + (4*d) ∧ -(4*a) + 3*(4*b+2) - 3*(4*c) + (4*d) ≤ 5)
    (h0257 : -13 ≤ -7*(4*c) + 3*(4*e+2) ∧ -7*(4*c) + 3*(4*e+2) ≤ 13)
    (h1367 : -13 ≤ 5*(4*a) - 8*(4*d) + 5*(4*e+2) ∧ 5*(4*a) - 8*(4*d) + 5*(4*e+2) ≤ 13)
    (h4567 : -5 ≤ -(4*b+2) + 3*(4*c) - 3*(4*d) + (4*e+2) ∧ -(4*b+2) + 3*(4*c) - 3*(4*d) + (4*e+2) ≤ 5)
    : False := by
  by_cases h : a = 0 <;> by_cases k : a < 0 <;>
    by_cases l : b = 3*a <;> by_cases m : d = 3*b+1 <;> omega

theorem radial_4 (a b c d : Int)
    (h012 : -2 ≤ (2*a) ∧ (2*a) ≤ 2)
    (h015 : -16 ≤ (2*d) ∧ (2*d) ≤ 16)
    (h023 : -6 ≤ -9*(2*a) + 4*(2*b) ∧ -9*(2*a) + 4*(2*b) ≤ 6)
    (h024 : -2 ≤ -4*(2*a) + (2*c+1) ∧ -4*(2*a) + (2*c+1) ≤ 2)
    (h034 : -10 ≤ -16*(2*b) + 9*(2*c+1) ∧ -16*(2*b) + 9*(2*c+1) ≤ 10)
    (h035 : -16 ≤ -25*(2*b) + 9*(2*d) ∧ -25*(2*b) + 9*(2*d) ≤ 16)
    (h045 : -16 ≤ -25*(2*c+1) + 16*(2*d) ∧ -25*(2*c+1) + 16*(2*d) ≤ 16)
    (h125 : -5 ≤ -8*(2*a) + (2*d) ∧ -8*(2*a) + (2*d) ≤ 5)
    (h134 : -10 ≤ -15*(2*b) + 8*(2*c+1) ∧ -15*(2*b) + 8*(2*c+1) ≤ 10)
    (h145 : -5 ≤ -8*(2*c+1) + 5*(2*d) ∧ -8*(2*c+1) + 5*(2*d) ≤ 5)
    : False := by
  by_cases h : a = 0 <;> by_cases k : a < 0 <;>
    by_cases l : c = 4*a <;> omega

theorem radial_6 (t a b c : Int)
    (h012 : -3 ≤ 3*t + (3*a+1) ∧ 3*t + (3*a+1) ≤ 3)
    (h014 : -15 ≤ 15*t + (3*c) ∧ 15*t + (3*c) ≤ 15)
    (h024 : -3 ≤ 3*t - 4*(3*a+1) + (3*c) ∧ 3*t - 4*(3*a+1) + (3*c) ≤ 3)
    (h034 : -15 ≤ 7*t - 16*(3*b+t) + 9*(3*c) ∧ 7*t - 16*(3*b+t) + 9*(3*c) ≤ 15)
    (h123 : -7 ≤ -8*(3*a+1) + 3*(3*b+t) ∧ -8*(3*a+1) + 3*(3*b+t) ≤ 7)
    (h124 : -4 ≤ -5*(3*a+1) + (3*c) ∧ -5*(3*a+1) + (3*c) ≤ 4)
    (h134 : -14 ≤ -15*(3*b+t) + 8*(3*c) ∧ -15*(3*b+t) + 8*(3*c) ≤ 14)
    : 3*t - 4*(3*a+1) + (3*c) = 2 := by
  by_cases h : t = 0 <;> by_cases k : a+t = 0 <;> omega

theorem radial_7 (t u a b : Int)
    (ht : 0 ≤ t ∧ t ≤ 1)
    (h013 : -5 ≤ 5*t - 6*u + (3*b+1-t) ∧ 5*t - 6*u + (3*b+1-t) ≤ 5)
    (h023 : -1 ≤ t - 2*(3*a) + (3*b+1-t) ∧ t - 2*(3*a) + (3*b+1-t) ≤ 1)
    (h123 : -4 ≤ 3*u - 5*(3*a) + 2*(3*b+1-t) ∧ 3*u - 5*(3*a) + 2*(3*b+1-t) ≤ 4)
    : 6*t - 6*u - 2*(3*a) + 2*(3*b+1-t) ≥ 0 := by omega

/-! Weighted moments. -/

def s (d : Nat) : Int := (0:Int)^d - 2*1^d + 3^d + 4^d - 2*6^d + 7^d
def t (d : Nat) : Int := (1:Int)^d - 3*2^d + 2*3^d + 2*4^d - 3*5^d + 6^d
def eOdd (d : Nat) : Int := -(1:Int)^d + 3*3^d - 3*5^d + 7^d

theorem moment_values :
    s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 144 ∧
    t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 0 ∧ t 4 = 48 ∧
    s 4 + t 4 = 192 ∧ eOdd 0 = 0 ∧ eOdd 1 = 0 ∧ eOdd 2 = 0 := by
  decide +kernel

/-- E-weights on the ordered radii for j = 5, 6, 7. -/
def eFive (d : Nat) : Int := 2*(1:Int)^d - 2*3^d - 6^d + 10^d
def eSix (d : Nat) : Int := 3*(0:Int)^d - 4*4^d + 16^d
def eSeven (d : Nat) : Int := 6*(0:Int)^d - 6*1^d - 2*3^d + 2*6^d

theorem radial_moments :
    eFive 0 = 0 ∧ eFive 1 = 0 ∧ eFive 2 = 48 ∧
    eSix 0 = 0 ∧ eSix 1 = 0 ∧ eSix 2 = 192 ∧
    eSeven 0 = 0 ∧ eSeven 1 = 0 ∧ eSeven 2 = 48 := by
  decide +kernel

/-! Rational constants. For the shift identities the common denominator
is 50 * 199999, with the middle interval of length 199999/100000. -/

theorem shift_parameters :
    let D := 50*199999
    let u := 51*199999
    let v := 51*200001
    let m := v - 101*100001
    u * 200001 = v * 199999 ∧
    (D+u)*100001 + m*199999 = v*199999 ∧
    0 < m ∧ m < D ∧ D < u ∧ u < v ∧ v < 2*D ∧
    24*(3*D-u) > 21*D ∧ 24*(3*m+v) > 21*D := by
  decide +kernel

theorem curvature_margins :
    20 * 692970003 > 504997475 ∧
    20 * 976986054 > 84999575 ∧
    20 * 29670003 > 504997475 ∧
    100 * 8 * 192 < 7 * 10^6 ∧ 192 * 1000 < 10^10 := by
  decide +kernel

def count : Nat := 10^10
def size : Nat := 4 + 4*count + count^2

theorem coloring_and_volume :
    let D := 10^97
    8 * (2+3*4002) * 4^8 < count ∧
    size = 100000000040000000004 ∧
    10^20 < size ∧ size < 2*10^20 ∧
    (120*D + 10^7 - 600)*(D-6)^3 * 1000 > 120*D^3*(1000*D + 10^7) := by
  decide +kernel

theorem projection_slack :
    10^30 * 10^1700 < 10^2000 ∧
    (80*10^30+1)*(3*10^100*40320*10^8) < 10^2000 ∧
    2 < 84*10^1588 ∧ 10^6 * 10^60 * 10^1500 < 10^1700 := by
  decide +kernel

theorem score_slack :
    let M := 10^60
    let A := 10^10
    (M-512*10^6)*M > 256*10^6*10^97*A ∧
    M*39*10^200 > 1000*10^224 ∧
    6*10^6*M < 10^90 ∧
    16*25*1000^2 < M ∧ 20*10^205 < 10^210 := by
  decide +kernel

/-- Coarse improvement bounds after rationalizing the cube roots. -/
theorem gap_constants :
    4^3 > 2*3^3 ∧ 4^2 < 2*3^2 ∧ 2*5^3 > 3*4^3 ∧
    10^114 > 5*10^93*size ∧ 10^113 < 10^93*size := by
  decide +kernel

#print axioms forbidden
#print axioms radial_4
#print axioms radial_6
#print axioms radial_7
#print axioms moment_values
#print axioms radial_moments
#print axioms shift_parameters
#print axioms curvature_margins
#print axioms coloring_and_volume
#print axioms projection_slack
#print axioms score_slack
#print axioms gap_constants

end SymmetricQuadraticLift
