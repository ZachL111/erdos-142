import Init

/-!
All constants in this file are exact rationals. The two coefficient
tables use positive integer common denominators to match Gains.lean.
-/

open Std
namespace DoubleCompression

def A : Rat := 17138 / 10000
def t : Rat := 1000001 / 1000000
def s : Rat := 57246 / 100000
def nu : Rat := 1431005 / 10000000
def nuCap : Rat := 1431015 / 10000000
def slope : Rat := 500001 / 1000000
def Bmin : Rat := 2427598 / 1000000
def epsJ : Rat := 30 / 100
def x₁ : Rat := 70 / 100
def x₂ : Rat := 572461 / 1000000
def b₁ : Rat := 3*A/2
def b₂ : Rat := 38 / 10
def p : Rat := 341 / 1000
def l₂ : Rat := 858 / 1000
def w : Rat := 55 / 100
def y : Rat := 8 / 100
def c : Rat := 37 / 100

def l : Rat := 2*s/b₁
def u : Rat := 2*s/b₂
def K : Rat := 1-p + p*(s/x₂)
def z : Rat := (s/x₂)*l₂
def L : Rat := 2*(1-K) + (1-p)*l + p*z
def G : Rat := 3*(1-K) + 2*p*z
def alpha : Rat := L+K-1
def ell : Rat := 1-L+G
def theta : Rat := l*l / ((7+l)*(2-l))
def coverage : Rat := 7*l / (7+l)
def margin : Rat := 2 / 100000
def units : Rat := 2000000
def denLow : Rat := 126902328590801530500000
def denHigh : Rat := 222973559500000

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem basic :
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < 2 ∧
    2 < Bmin ∧ Bmin < 2*A-t ∧
    0 ≤ nu ∧ nu < nuCap ∧ nuCap < (Bmin-t)/2 ∧
    1/2 < slope ∧ slope < 2/3 ∧
    nu = 1-A/2 + 1/2000000 ∧
    1/(2+A) = 5000/18569 ∧ 7/26 < 1/(2+A) := by decide +kernel

theorem ranks :
    0 < s ∧ s+nu < 1 ∧ nu < s/2 ∧
    (A+s)/2 + nu < 3/2 ∧ 3/2 < A ∧
    2*nu < epsJ ∧ epsJ < Bmin-t ∧ t + 2*epsJ + nu < A+s ∧
    2*(A+s) < 8*s := by decide +kernel

theorem experiments :
    s < x₁ ∧ x₁ < 1-nu ∧ s < x₂ ∧ x₂ < 1-nu ∧
    0 < b₁ ∧ b₁ < b₂ ∧ 0 < l ∧ l < 1 ∧ 0 < u ∧ u < 1 ∧
    0 < 2*x₁/b₁ ∧ 2*x₁/b₁ < 1 ∧ 0 < 2*x₁/b₂ ∧ 2*x₁/b₂ < 1 ∧
    0 < l₂ ∧ l₂ < 1 ∧ l₂*t < Bmin ∧ 2*x₂-l₂*t-2*nu > 0 := by
  decide +kernel

theorem signs :
    0 < p ∧ p < 1 ∧ 0 < w ∧ 0 < y ∧ 0 < c ∧ w+y+c = 1 ∧
    0 < G ∧ G < L ∧ L < 1 ∧ 0 < alpha ∧ 0 < ell ∧
    0 < 1-u ∧ 0 < theta ∧ 0 < coverage ∧
    coverage = l + (l-2)*theta ∧
    0 < 1-l+(5/3-l)*theta := by decide +kernel

theorem scaled_domain :
    0 < units ∧ 0 < margin ∧ 0 < denLow ∧ 0 < denHigh ∧
    units*Bmin = 4855196 ∧ units*nuCap = 286203 ∧
    1000000*slope = 500001 ∧
    units*b₁ = 5141400 ∧ units*b₂ = 7600000 ∧
    units*(3*A) = 10282800 ∧ units*s = 1144920 ∧
    units*(A+s/2) = 4000060 ∧ units*(A+s) = 4572520 ∧
    units*(2*t+margin) = 4000044 := by decide +kernel

/-- Order of coefficients is B, s, g, D and the two pivot losses.
    Use a minus sign for s, g and both losses. -/
theorem low_coefficients :
    denLow * (1+c*theta/3) = 127170544695713074686250 ∧
    denLow * (1+c*theta) = 127706976905536163058750 ∧
    denLow * (w*K+y+c*(1+theta)) = 127706935329722741349975 ∧
    denLow * (w*alpha+y*u+c*coverage) = 63625967802985732862598 ∧
    denLow * ((w*(1-p)+c*(1+theta))*l) = 41755602010954477054710 ∧
    denLow * (y*u) = 3058800295793273437896 := by
  decide +kernel

/-- Slope in d, slopes of the two losses and the three weights. -/
theorem high_coefficients :
    denHigh * (w*(1-L)+y*(1-u)) = 63224767173633 ∧
    denHigh * (w*ell) = 122522310905878 ∧
    denHigh * (y*(1-u)) = 12463423965416 ∧
    denHigh * w = 122635457725000 ∧
    denHigh * y = 17837884760000 ∧
    denHigh * c = 82500217015000 := by decide +kernel

#print axioms basic
#print axioms ranks
#print axioms experiments
#print axioms signs
#print axioms scaled_domain
#print axioms low_coefficients
#print axioms high_coefficients
end DoubleCompression
