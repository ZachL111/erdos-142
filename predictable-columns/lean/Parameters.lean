import Init

/-!
All constants in this file are exact rationals. The low coefficient
table uses a positive integer common denominator to match Gains.lean.
-/

open Std
namespace PredictableColumns

def A : Rat := 171285 / 100000
def t : Rat := 1000001 / 1000000
def s : Rat := 57433 / 100000
def nu : Rat := 1435755 / 10000000
def nuCap : Rat := 1435765 / 10000000
def slope : Rat := 500001 / 1000000
def Bmin : Rat := 2425698 / 1000000
def epsJ : Rat := 30 / 100
def x₁ : Rat := 1407280799 / 1736049625
def x₂ : Rat := 856 / 1000
def b₁ : Rat := 3*A/2
def b₂ : Rat := 297 / 100
def p : Rat := 84 / 1000
def l₂ : Rat := 999 / 1000
def c : Rat := 674 / 1000

def l : Rat := 2*s/b₁
def u : Rat := 2*s/b₂
def K : Rat := (1-p)*(s/x₁) + p*(s/x₂)
def z : Rat := (s/x₂)*l₂
def L : Rat := 2*(1-K) + (1-p)*u + p*z
def G : Rat := 3*(1-K) + 2*p*z
def alpha : Rat := L+K-1
def ell : Rat := 1-L+G
def theta : Rat := l*l / ((35/8+l)*(2-l))
def coverage : Rat := (35/8)*l / (35/8+l)
def margin : Rat := 1 / 100000
def units : Rat := 2000000
def denLow : Rat := 2284930776113360100000000000

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem basic :
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < 2 ∧
    2 < Bmin ∧ Bmin < 2*A-t ∧
    0 ≤ nu ∧ nu < nuCap ∧ nuCap < (Bmin-t)/2 ∧
    1/2 < slope ∧ slope < 2/3 ∧
    nu = 1-A/2 + 1/2000000 ∧
    1/(2+A) = 20000/74257 ∧ 625/2321 < 1/(2+A) := by decide +kernel

theorem ranks :
    0 < s ∧ s+nu < 1 ∧ nu < s/2 ∧
    (A+s)/2 + nu < 3/2 ∧ 3/2 < A ∧
    2*nu < epsJ ∧ epsJ < Bmin-t ∧ t + 2*epsJ + nu < A+s ∧
    A+s < 4*s ∧ A+s-2-nu = 1436045/10000000 ∧ 0 < A+s-2-nu := by decide +kernel

theorem experiments :
    s < x₁ ∧ x₁ < x₂ ∧ x₂ < 1-nu ∧
    0 < b₁ ∧ b₁ < b₂ ∧ 1/4 < l ∧ l < 1/2 ∧ 0 < u ∧ u < 1 ∧
    0 < 2*x₁/b₁ ∧ 2*x₁/b₁ < 1 ∧ 0 < 2*x₁/b₂ ∧ 2*x₁/b₂ < 1 ∧
    0 < l₂ ∧ l₂ < 1 ∧ l₂*t < Bmin ∧ 2*x₂-l₂*t-2*nu > 0 := by
  decide +kernel

theorem signs :
    0 < p ∧ p < 1 ∧ 0 < c ∧ c < 1 ∧ K = 70535/100000 ∧
    0 < G ∧ G < L ∧ L < 1 ∧ 0 < alpha ∧ 0 < ell ∧
    0 < 1-u ∧ 0 < theta ∧ 0 < coverage ∧
    coverage = l + (l-2)*theta ∧
    0 < 1-l+(5/3-l)*theta ∧
    1 < 2*(1-l)*(1+theta) := by decide +kernel

theorem scaled_domain :
    0 < units ∧ 0 < margin ∧ 0 < denLow ∧
    units*Bmin = 4851396 ∧ units*nuCap = 287153 ∧
    1000000*slope = 500001 ∧
    units*b₁ = 5138550 ∧ units*b₂ = 5940000 ∧
    units*(3*A) = 10277100 ∧ units*s = 1148660 ∧
    units*(A+s/2) = 4000030 ∧ units*(A+s) = 4574360 ∧
    units*(2*t+margin) = 4000024 ∧ 1000*c = 674 := by decide +kernel

/-- Order of coefficients is B, s, g, D and the two pivot losses.
    Use a minus sign for s, g and both losses. -/
theorem low_coefficients :
    denLow * (1+c*theta/3) = 2298632940135307735200000000 ∧
    denLow * (1+c*theta) = 2326037268179203005600000000 ∧
    denLow * ((1-c)*K+c*(1+theta)) = 2106556186041935699170410000 ∧
    denLow * ((1-c)*alpha+c*coverage) = 1149989929190823759006992963 ∧
    denLow * (c*(1+theta)*l) = 706893411433988959200000000 ∧
    denLow * ((1-c)*(1-p)*u) = 263888928385545383366244800 := by
  decide +kernel

#print axioms basic
#print axioms ranks
#print axioms experiments
#print axioms signs
#print axioms scaled_domain
#print axioms low_coefficients
end PredictableColumns
