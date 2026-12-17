import Init

/-! Exact rational checks for Conditional columns and three-term progressions.
The thirteen rows are indexed from zero. A label with i earlier rows has
i = 0,...,13. The last label is checked separately. -/

open Std
namespace ConditionalColumns

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def A : Rat := 17109/10000
def t : Rat := 10000001/10000000
def s : Rat := 578725/1000000
def nu : Rat := 1445501/10000000
def cap : Rat := 1445502/10000000
def slope : Rat := 5000001/10000000
def bmin : Rat := 24217998/10000000
def a : Rat := A/3
def P : Rat := 3*A/2
def H : Rat := A+s/2
def Ht : Rat := A+a/2
def X : Rat := A+s
def c : Rat := 5051991170/10000000000
def w : Rat := 2294473457/10000000000
def r : Rat := 560550156/10000000000
def x2 : Rat := 6445511/10000000
def l2 : Rat := 999999/1000000
def margin : Rat := 1/50000

structure Row where
  gap : Rat
  mass : Rat
  u : Rat
  q : Rat

def rows : List Row := [
  ⟨110/1000, 47106846/10000000000, 2172681186/10000000000, 1354835069/10000000000⟩,
  ⟨90/1000, 266581697/10000000000, 666832714/10000000000, 2758169963/10000000000⟩,
  ⟨75/1000, 56008345/10000000000, 615926622/10000000000, 2818961050/10000000000⟩,
  ⟨62/1000, 82220063/10000000000, 569356748/10000000000, 2870827061/10000000000⟩,
  ⟨50/1000, 155472620/10000000000, 524393501/10000000000, 2918042797/10000000000⟩,
  ⟨39/1000, 117026454/10000000000, 23253/10000000000, 20000/10000000000⟩,
  ⟨31/1000, 117403458/10000000000, 8496688/10000000000, 56427540/10000000000⟩,
  ⟨24/1000, 166638003/10000000000, 420647143/10000000000, 3018228416/10000000000⟩,
  ⟨19/1000, 198808770/10000000000, 399726639/10000000000, 3037170795/10000000000⟩,
  ⟨15/1000, 278131895/10000000000, 382769378/10000000000, 3052250852/10000000000⟩,
  ⟨12/1000, 392184330/10000000000, 369923435/10000000000, 3063518098/10000000000⟩,
  ⟨10/1000, 211786316/10000000000, 361298818/10000000000, 3071009315/10000000000⟩,
  ⟨8/1000, 3616420/10000000000, 352625860/10000000000, 3078484369/10000000000⟩]

def Row.b (i : Row) := s-i.gap
def Row.l (i : Row) := 2*i.b/P
def Row.x (i : Row) := (1-i.q)*i.b/(1-i.u-i.q*i.b/x2)
def Row.z (i : Row) := l2*i.b/x2
def Row.L (i : Row) := 2*i.u+(1-i.q)*i.l+i.q*i.z
def Row.G (i : Row) := 3*i.u+2*i.q*i.z

def flag : Rat := 2289575/1000000
def lc : Rat := 2*s/P
def rc : Rat := (A+s)/s
def cc : Rat := (rc+1)*(1-1/(2*rc))
def tc : Rat := lc*lc/((cc+lc)*(2-lc))
def ac : Rat := lc-(2-lc)*tc
def lw : Rat := 1019/2500
def uw : Rat := 5923/20000
def rho : Rat := 1088417351/10000000000
def xw : Rat := s/(1-uw)
def Lw : Rat := lw+2*uw
def Gw : Rat := 3*uw
def tw : Rat := rho/(1-rho)
def aw : Rat := (Lw-uw-4*rho/3)/(1-rho)
def Bc : Rat := 3*(H+s/(2*rho))/2
def Bt : Rat := t+3*Ht
def clip : Rat := 2/10000000
def j : Rat := 19/100
def slopeBonus : Rat := lc*j/P
def costBonus : Rat := slopeBonus*j/2
def maxBonus : Rat := slopeBonus-costBonus/(2*(P-bmin))
def knot : Rat := P-j/4

def Bw : Rat := 2*s/lw
def E : Rat := (A+clip-slope*bmin)/(2/3-slope)
def pos (v : Rat) := max 0 v
def weight (l : List Row) (f : Row → Rat) : Rat :=
  l.foldl (fun y e => y + e.mass * f e) 0

theorem basic :
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < 2 ∧ 2 < bmin ∧ bmin < 2*A-t ∧
    0 < nu ∧ nu < cap ∧ cap < (bmin-t)/2 ∧ 1/2 < slope ∧ slope < 2/3 ∧
    2*nu < (3/10) ∧ (3/10) < bmin-t ∧
    1-A/2 < nu ∧ nu < 3/20 ∧ 17/10 < A ∧ 17/10+nu < 2 ∧
    1/(2+A) = 10000/37109 ∧ 125/464 < 1/(2+A) := by decide +kernel

def eps : Rat := 1/100000000000
def Row.valid (i : Row) : Bool := decide
  (0 < i.mass ∧ 0 < i.u ∧ i.u < 1 ∧ 0 < i.q ∧ i.q < 1 ∧
   s/2+nu < i.b ∧ i.b < s ∧ i.b < i.x ∧ i.x < 1-nu ∧ i.b < x2 ∧
   1-i.u = (1-i.q)*i.b/i.x+i.q*i.b/x2 ∧ 2*i.x/P < 1 ∧
   0 < i.G ∧ i.G < i.L ∧ i.L < 1 ∧ 0 < i.L-i.u)

theorem scales :
    rows.length = 13 ∧ c+w+r+weight rows (fun _ => 1) = 1 ∧
    0 < r ∧ 0 < c ∧ 0 < w ∧ rows.all Row.valid = true ∧
    0 < l2 ∧ l2 < 1 ∧ l2*t < bmin ∧ x2 < 1-nu ∧
    2*x2-l2*t > 2*nu ∧ 1/rc < lc ∧ lc < (rc+1)/(2*rc) ∧
    flag < X-8*eps ∧ X < bmin ∧ 0 < ac ∧ 0 < tc := by decide +kernel

theorem mixed :
    0 < uw ∧ uw < 1 ∧ s < xw ∧ xw < 1-nu ∧ 0 < lw ∧ lw*xw/s < 1 ∧
    0 < Gw ∧ Gw < Lw ∧ Lw < 1 ∧ 0 < aw ∧ 0 < rho ∧ rho < 1 ∧
    rho+(1-rho)/500 < 1/9 ∧ 1/9 < Lw-Gw ∧
    Lw-Gw = 11145/100000 ∧ 0 < tw := by decide +kernel

theorem conditional_parameters :
    23*eps < clip ∧ 0 < j ∧ j < 2*(P-bmin) ∧
    0 < maxBonus ∧ maxBonus < 1-lc ∧
    bmin < knot ∧ knot < P ∧ slopeBonus * (2*P-2*knot) = costBonus ∧
    2*P*slopeBonus = 2*lc*j ∧ 2*P*costBonus = lc*j*j ∧
    0 < (1+tc)*(1-lc-maxBonus)+2*tc/3 := by decide +kernel

def Y := weight rows (fun i => 1-i.L)-w*Lw/(1-rho)-c*(1+tc)*maxBonus
def base := (1-r)*H+r*Ht-2*t
def high (d : Rat) : Rat :=
  base+Y*d+w*pos (d-X)/(1-rho) +
  c*(1-lc)*((1+tc)*min flag d+2*tc/lc*pos (d-flag)) -
  weight rows (fun i => min H (pos (d-A-i.b)))
def cuts := [0,flag,X] ++ rows.map (fun i => A+i.b) ++ rows.map (fun i => A+i.b+H)

theorem final_label :
    0 < Y+c*(1+tc)*(1-lc)+w/(1-rho) ∧ 0 < r/3-2*w*tw/3 ∧
    0 < Y+c*(2*tc/lc)*(1-lc)+w/(1-rho) ∧
    r/2 < weight rows Row.L+c*ac+w*aw ∧ Bt < Bc ∧ Ht+a = P ∧
    cuts.length = 29 := by decide +kernel

#print axioms basic
#print axioms scales
#print axioms mixed
#print axioms conditional_parameters
#print axioms final_label
end ConditionalColumns
