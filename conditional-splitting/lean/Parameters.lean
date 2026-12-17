import Init

/-!
All constants in this file are exact rationals. The two coefficient
tables use positive integer common denominators to match Gains.lean.
-/

open Std
namespace ConditionalSplitting

def A : Rat := 17136 / 10000
def t : Rat := 1000001 / 1000000
def s : Rat := 57284 / 100000
def nu : Rat := 1432005 / 10000000
def nuCap : Rat := 1432015 / 10000000
def slope : Rat := 500001 / 1000000
def Bmin : Rat := 2427198 / 1000000
def epsJ : Rat := 30 / 100
def x₁ : Rat := 70 / 100
def x₂ : Rat := 572841 / 1000000
def b₁ : Rat := 3*A/2
def b₂ : Rat := 38 / 10
def p : Rat := 341 / 1000
def l₂ : Rat := 859 / 1000
def w : Rat := 587 / 1000
def y : Rat := 85 / 1000
def c : Rat := 328 / 1000

def l : Rat := 2*s/b₁
def u : Rat := 2*s/b₂
def K : Rat := 1-p + p*(s/x₂)
def z : Rat := (s/x₂)*l₂
def L : Rat := 2*(1-K) + (1-p)*l + p*z
def G : Rat := 3*(1-K) + 2*p*z
def alpha : Rat := L+K-1
def ell : Rat := 1-L+G
def theta : Rat := l*l / ((35/8+l)*(2-l))
def coverage : Rat := (35/8)*l / (35/8+l)
def margin : Rat := 1 / 100000
def units : Rat := 2000000
def denLow : Rat := 6011023520714325060150000000
def denHigh : Rat := 194279025150000000

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem basic :
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < 2 ∧
    2 < Bmin ∧ Bmin < 2*A-t ∧
    0 ≤ nu ∧ nu < nuCap ∧ nuCap < (Bmin-t)/2 ∧
    1/2 < slope ∧ slope < 2/3 ∧
    nu = 1-A/2 + 1/2000000 ∧
    1/(2+A) = 625/2321 ∧ 5000/18569 < 1/(2+A) := by decide +kernel

theorem ranks :
    0 < s ∧ s+nu < 1 ∧ nu < s/2 ∧
    (A+s)/2 + nu < 3/2 ∧ 3/2 < A ∧
    2*nu < epsJ ∧ epsJ < Bmin-t ∧ t + 2*epsJ + nu < A+s ∧
    2*(A+s) < 8*s := by decide +kernel

theorem experiments :
    s < x₁ ∧ x₁ < 1-nu ∧ s < x₂ ∧ x₂ < 1-nu ∧
    0 < b₁ ∧ b₁ < b₂ ∧ 1/4 < l ∧ l < 5/8 ∧ 0 < u ∧ u < 1 ∧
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
    units*Bmin = 4854396 ∧ units*nuCap = 286403 ∧
    1000000*slope = 500001 ∧
    units*b₁ = 5140800 ∧ units*b₂ = 7600000 ∧
    units*(3*A) = 10281600 ∧ units*s = 1145680 ∧
    units*(A+s/2) = 4000040 ∧ units*(A+s) = 4572880 ∧
    units*(2*t+margin) = 4000024 := by decide +kernel

/-- Order of coefficients is B, s, g, D and the two pivot losses.
    Use a minus sign for s, g and both losses. -/
theorem low_coefficients :
    denLow * (1+c*theta/3) = 6028449018186449070039600000 ∧
    denLow * (1+c*theta) = 6063300013130697089818800000 ∧
    denLow * (w*K+y+c*(1+theta)) = 6063297912707464341422116950 ∧
    denLow * (w*alpha+y*u+c*coverage) = 3021555617434161414007870823 ∧
    denLow * ((w*(1-p)+c*(1+theta))*l) = 1938507349756386585133973915 ∧
    denLow * (y*u) = 154044816135004993280940900 := by
  decide +kernel

/-- Slope in d, slopes of the two losses and the three weights. -/
theorem high_coefficients :
    denHigh * (w*(1-L)+y*(1-u)) = 58674148831389827 ∧
    denHigh * (w*ell) = 113949330386570393 ∧
    denHigh * (y*(1-u)) = 11534918335019100 ∧
    denHigh * w = 114041787763050000 ∧
    denHigh * y = 16513717137750000 ∧
    denHigh * c = 63723520249200000 := by decide +kernel

#print axioms basic
#print axioms ranks
#print axioms experiments
#print axioms signs
#print axioms scaled_domain
#print axioms low_coefficients
#print axioms high_coefficients
end ConditionalSplitting
