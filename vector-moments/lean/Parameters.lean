import Init

/-! Rational constants in Vector moments and three-term progressions.
Every computation below is a kernel reduction on exact rationals. -/

open Std
namespace VectorMoments

def A : Rat := 1712/1000
def t : Rat := 10000001/10000000
def s : Rat := 57619/100000
def nu : Rat := 1440001/10000000
def cap : Rat := 1440002/10000000
def slope : Rat := 5000001/10000000
def bmin : Rat := 24239998/10000000
def epsJ : Rat := 3/10
def a : Rat := A/3
def P : Rat := 3*A/2
def H : Rat := A+s/2
def Ht : Rat := A+a/2
def eps : Rat := 1/100000000000
def eta : Rat := 4*eps
def xi : Rat := A+s-2*eta

def m : Rat := 3198284/10000000
def c : Rat := 5334772/10000000
def w : Rat := 1180615/10000000
def r : Rat := 286329/10000000
def lm : Rat := 4487455/10000000
def w2 : Rat := 1545049/10000000
def u : Rat := 2411756/10000000
def x2 : Rat := 644001/1000000
def l2 : Rat := 999999/1000000
def x1 : Rat := (1-w2)*s/(1-u-w2*s/x2)
def z : Rat := l2*s/x2
def L : Rat := 2*u+(1-w2)*lm+w2*z
def G : Rat := 3*u+2*w2*z
def am : Rat := L-u
def flag : Rat := 228816/100000
def lc : Rat := 2*s/P
def rc : Rat := (A+s)/s
def cc : Rat := (rc+1)*(1-1/(2*rc))
def tc : Rat := lc*lc/((cc+lc)*(2-lc))
def ac : Rat := lc-(2-lc)*tc
def lw : Rat := 2982342/10000000
def uw : Rat := 18675/100000
def rho : Rat := 1081466/10000000
def xw : Rat := s/(1-uw)
def Lw : Rat := lw+2*uw
def Gw : Rat := 3*uw
def tw : Rat := rho/(1-rho)
def aw : Rat := (Lw-uw-4*rho/3)/(1-rho)
def Bc : Rat := 3*(H+s/(2*rho))/2
def Bt : Rat := t+3*Ht
def margin : Rat := 1/100000
def units : Rat := 30000000
def denLow : Rat := 77370437458154889225846993457961550000000000000000000

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem basic :
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < 2 ∧ 2 < bmin ∧ bmin < 2*A-t ∧
    0 < nu ∧ nu < cap ∧ cap < (bmin-t)/2 ∧ 1/2 < slope ∧ slope < 2/3 ∧
    2*nu < epsJ ∧ epsJ < bmin-t ∧
    1-A/2 < nu ∧ nu < 3/20 ∧ 17/10 < A ∧ 17/10+nu < 2 ∧
    1/(2+A) = 125/464 ∧ 80/297 < 1/(2+A) := by decide +kernel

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
    1/rc < lc ∧ lc < (rc+1)/(2*rc) ∧ 0 < ac ∧ 0 < tc := by decide +kernel

theorem mixed :
    0 < uw ∧ uw < 1 ∧ s < xw ∧ xw < 1-nu ∧ 0 < lw ∧ lw*xw/s < 1 ∧
    0 < Gw ∧ Gw < Lw ∧ Lw < 1 ∧ 0 < aw ∧ 0 < rho ∧ rho < 1 ∧
    rho+(1-rho)/500 < 1/9 ∧ 1/9 < Lw-Gw ∧
    Lw-Gw = 1114842/10000000 ∧ 0 < tw := by decide +kernel

def yf : Rat := m*(1-L)-w*Lw/(1-rho)
def y1 : Rat := yf+c*(1+tc)*(1-lc)
def y2 : Rat := yf+c*(2*tc/lc)*(1-lc)
def y3 : Rat := y2+w/(1-rho)

theorem high_parameters :
    0 < m ∧ 0 < c ∧ 0 < w ∧ 0 < r ∧ m+c+w+r = 1 ∧
    y1+w/(1-rho) > 345/1000 ∧ r/3 > 2*w*tw/3 ∧
    m*L+c*ac+w*aw > r/2 ∧ P = Ht+a ∧ Bt < Bc ∧
    (1-r)*H+r*Ht > 2*t+margin := by decide +kernel

theorem predictor_parameters :
    0 < 1-L+G ∧ 1-L+G < 1 ∧ 0 < y1 ∧ y2 < 0 ∧ 0 < y3 ∧ y3 < m ∧
    0 < H ∧ flag < A+s ∧
    y1*flag+y2*(A+s-flag)+(y3-m)*H > 586/100000 := by decide +kernel

theorem scaled_domain :
    0 < units ∧ 0 < denLow ∧ 0 < margin ∧
    units*bmin = 72719994 ∧ units*cap = 4320006 ∧
    10000000*slope = 5000001 ∧ units*(3*A) = 154080000 ∧
    10000000*lm = 4487455 ∧ 10000000*lw = 2982342 ∧ lc*P = 2*s ∧
    units*s = 17285700 ∧ units*(2*s) = 34571400 ∧
    units*P = 77040000 ∧ units*Ht = 59920000 ∧
    units*(2*t+margin) = 60000306 := by decide +kernel

theorem low_parameters :
    denLow*(m+c*(1+tc/3)+w*(1+tw/3)) = 75896862612421044058396018471769997564010000000000000 ∧
    denLow*(m+c*(1+tc)+w*(1+tw)) = 77380392918344559978923577257351827222020000000000000 ∧
    denLow*(m*(1-u)+c*(1+tc)+w*(1+tw)*(1-uw)) = 69499723229510173268691825590080414868046647688000000 ∧
    denLow*(m*am+c*ac+w*aw) = 39056098615044927814640063528063811187801047622299221 ∧
    denLow*m*(1-w2) = 20921998800332769789456791635144090829707899702000000 ∧
    denLow*c*(1+tc)*lc = 19023697841017502734252809088003259422340000000000000 ∧
    denLow*w*(1+tw) = 10242120400018605585107748446254875000000000000000000 ∧
    denLow*r = 2215339998695603127714754378982467264995000000000000 := by decide +kernel

#print axioms basic
#print axioms scales
#print axioms atom_parameters
#print axioms mixed
#print axioms high_parameters
#print axioms predictor_parameters
#print axioms scaled_domain
#print axioms low_parameters
end VectorMoments
