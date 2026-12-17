import Init

/-! Rational constants in Mixed moments and three-term progressions.
Every computation below is a kernel reduction on exact rationals. -/

open Std
namespace MixedMoments

def A : Rat := 17125/10000
def t : Rat := 10000001/10000000
def s : Rat := 57509/100000
def nu : Rat := 1437501/10000000
def cap : Rat := 1437502/10000000
def slope : Rat := 5000001/10000000
def bmin : Rat := 24249998/10000000
def epsJ : Rat := 3/10
def a : Rat := A/3
def P : Rat := 3*A/2
def H : Rat := A+s/2
def Ht : Rat := A+a/2
def eps : Rat := 1/100000000000
def eta : Rat := 4*eps
def xi : Rat := A+s-2*eta

def m : Rat := 36370/100000
def c : Rat := 56086/100000
def w : Rat := 6073/100000
def r : Rat := 1471/100000
def lm : Rat := 42814/100000
def w2 : Rat := 188/1000
def u : Rat := 17935/100000
def x2 : Rat := 64376/100000
def l2 : Rat := 999999/1000000
def x1 : Rat := (1-w2)*s/(1-u-w2*s/x2)
def z : Rat := l2*s/x2
def L : Rat := 2*u+(1-w2)*lm+w2*z
def G : Rat := 3*u+2*w2*z
def am : Rat := L-u
def flag : Rat := 22875/10000
def lc : Rat := 2*s/P
def tc : Rat := lc*lc/((35/8+lc)*(2-lc))
def ac : Rat := lc-(2-lc)*tc
def lw : Rat := 29778/100000
def uw : Rat := 1865/10000
def rho : Rat := 10799/100000
def xw : Rat := s/(1-uw)
def Lw : Rat := lw+2*uw
def Gw : Rat := 3*uw
def tw : Rat := rho/(1-rho)
def aw : Rat := (Lw-uw-4*rho/3)/(1-rho)
def Bc : Rat := 3*(H+s/(2*rho))/2
def Bt : Rat := t+3*Ht
def margin : Rat := 1/100000
def units : Rat := 30000000
def denLow : Rat := 3272955315142010046780000000000000

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem basic :
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < 2 ∧ 2 < bmin ∧ bmin < 2*A-t ∧
    0 < nu ∧ nu < cap ∧ cap < (bmin-t)/2 ∧ 1/2 < slope ∧ slope < 2/3 ∧
    2*nu < epsJ ∧ epsJ < bmin-t ∧
    1-A/2 < nu ∧ nu < 3/20 ∧ 17/10 < A ∧ 17/10+nu < 2 ∧
    1/(2+A) = 80/297 ∧ 20000/74257 < 1/(2+A) := by decide +kernel

theorem scales :
    0 < a ∧ a < s ∧ s+nu < 1 ∧ nu < a/2 ∧
    (A+s)/2+nu < 3/2 ∧ 3/2 < A ∧
    t+2*epsJ+eps+nu < A+a-2*eta ∧ 214/100 < A+a-2*eta ∧
    xi-(xi-s/2)/(199/100) > (xi-s/2)/2+nu ∧
    0 < flag ∧ flag < xi ∧ xi < A+s ∧ A+s < 4*s := by decide +kernel

theorem atom_parameters :
    0 < w2 ∧ w2 < 1 ∧ 0 < u ∧ u < 1 ∧
    1-u = (1-w2)*s/x1+w2*s/x2 ∧
    s < x1 ∧ x1 < 1-nu ∧ s < x2 ∧ x2 < 1-nu ∧
    0 < lm ∧ lm*x1/s < 1 ∧ 0 < l2 ∧ l2 < 1 ∧ l2*t < bmin ∧
    2*x2-l2*t > 2*nu ∧ 0 < G ∧ G < L ∧ L < 1 ∧ 0 < am ∧
    1/4 < lc ∧ lc < 5/8 ∧ 0 < ac ∧ 0 < tc := by decide +kernel

theorem mixed :
    0 < uw ∧ uw < 1 ∧ s < xw ∧ xw < 1-nu ∧ 0 < lw ∧ lw*xw/s < 1 ∧
    0 < Gw ∧ Gw < Lw ∧ Lw < 1 ∧ 0 < aw ∧ 0 < rho ∧ rho < 1 ∧
    rho+(1-rho)/300 < 1/9 ∧ 1/9 < Lw-Gw ∧
    Lw-Gw = 11128/100000 ∧ 0 < tw := by decide +kernel

theorem high_parameters :
    0 < m ∧ 0 < c ∧ 0 < w ∧ 0 < r ∧ m+c+w+r = 1 ∧
    m*(1-L)-w*Lw/(1-rho) > 0 ∧ r/3 > 2*w*tw/3 ∧
    m*L+c*ac+w*aw > r/2 ∧ P = Ht+a ∧ Bt < Bc ∧
    c*(1+tc)*(1-lc)*flag > m*H ∧
    (1-r)*H+r*Ht > 2*t+margin := by decide +kernel

theorem scaled_domain :
    0 < units ∧ 0 < denLow ∧ 0 < margin ∧
    units*bmin = 72749994 ∧ units*cap = 4312506 ∧
    10000000*slope = 5000001 ∧ units*(3*A) = 154125000 ∧
    100000*lm = 42814 ∧ 100000*lw = 29778 ∧ lc*P = 2*s ∧
    units*s = 17252700 ∧ units*(2*s) = 34505400 ∧
    units*P = 77062500 ∧ units*Ht = 59937500 ∧
    units*(2*t+margin) = 60000306 := by decide +kernel

theorem low_parameters :
    denLow*(m+c*(1+tc/3)+w*(1+tw/3)) = 3249218543354170861470622800000000 ∧
    denLow*(m+c*(1+tc)+w*(1+tw)) = 3298035345149970426428136000000000 ∧
    denLow*(m*(1-u)+c*(1+tc)+w*(1+tw)*(1-uw)) = 3042984003001489099336435545900000 ∧
    denLow*(m*am+c*ac+w*aw) = 1648698532025940130958557806439493 ∧
    denLow*m*(1-w2) = 966583564671125031859275432000000 ∧
    denLow*c*(1+tc)*lc = 843949589000503429790354400000000 ∧
    denLow*w*(1+tw) = 222829986534427046940000000000000 ∧
    denLow*r = 48145172685738967788133800000000 := by decide +kernel

#print axioms basic
#print axioms scales
#print axioms atom_parameters
#print axioms mixed
#print axioms high_parameters
#print axioms scaled_domain
#print axioms low_parameters
end MixedMoments
