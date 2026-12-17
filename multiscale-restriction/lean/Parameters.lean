import Init

/-!
Rational parameter and contact tests for the 100-scale certificate.
The script checks the literal rows here against the distributed CSV.
The 101 minimizations are performed in the separate Python verifier.
-/
namespace Multiscale

def A : Rat := 1.7227
def eps : Rat := 1/1000000
def nu : Rat := 1-A/2+eps/2
def t : Rat := 1+nu+eps/2
def c : Rat := 3-t+eps
def cap : Rat := nu+eps
def sigma : Rat := (c-1)/c+eps
def mu : Rat := (2-c)/(3-c)
def bmin : Rat := (c*A-t)/(c-1)-eps
def bmid : Rat := 3*A/2
def bend : Rat := (A+cap-sigma*bmin)/(2/3-sigma)
def x₁ : Rat := 1-nu-eps
def x₂ : Rat := t/2+nu
def lam₂ : Rat := 1-eps
def first : Rat := 0.418
def last : Rat := 0.55464

structure Scale where
  s : Rat
  pivot : Nat
  single : Nat
  blend : Nat

def scales : List Scale := [
  ⟨0.4180000, 0, 517843751, 387750383⟩,
  ⟨0.4202698, 0, 18213690, 13124567⟩,
  ⟨0.4225247, 0, 20031118, 14423525⟩,
  ⟨0.4247645, 0, 22169757, 15951617⟩,
  ⟨0.4269891, 0, 24716286, 17770639⟩,
  ⟨0.4291986, 0, 27791199, 19966484⟩,
  ⟨0.4313929, 0, 31558322, 22655890⟩,
  ⟨0.4335719, 0, 36256966, 26009383⟩,
  ⟨0.4357356, 0, 42246437, 30282971⟩,
  ⟨0.4378838, 0, 50077702, 35869146⟩,
  ⟨0.4400166, 0, 60662382, 43417290⟩,
  ⟨0.4421339, 0, 75563411, 54040549⟩,
  ⟨0.4442356, 0, 97714339, 69828015⟩,
  ⟨0.4463216, 0, 133219725, 95126443⟩,
  ⟨0.4483919, 0, 196865844, 140463138⟩,
  ⟨0.4504465, 0, 334042506, 238150032⟩,
  ⟨0.4524852, 0, 219311637, 155292467⟩,
  ⟨0.4545081, 0, 24756628, 16158762⟩,
  ⟨0.4565149, 0, 25535580, 16658249⟩,
  ⟨0.4585057, 0, 26357806, 17185355⟩,
  ⟨0.4604804, 0, 27223962, 17740462⟩,
  ⟨0.4624389, 0, 28137432, 18325725⟩,
  ⟨0.4643812, 0, 29103485, 18944520⟩,
  ⟨0.4663072, 0, 30124900, 19598599⟩,
  ⟨0.4682167, 0, 31204579, 20289787⟩,
  ⟨0.4701098, 0, 32352584, 21024560⟩,
  ⟨0.4719863, 0, 33569676, 21803336⟩,
  ⟨0.4738461, 0, 51823436, 6742021⟩,
  ⟨0.4756893, 0, 61458580, 0⟩,
  ⟨0.4775156, 0, 64070922, 0⟩,
  ⟨0.4793251, 0, 66881459, 0⟩,
  ⟨0.4811176, 1, 0, 40795512⟩,
  ⟨0.4828931, 1, 0, 41657560⟩,
  ⟨0.4846514, 1, 0, 42543041⟩,
  ⟨0.4863925, 1, 11241769, 32215945⟩,
  ⟨0.4881162, 1, 26843614, 17554030⟩,
  ⟨0.4898226, 1, 27437424, 17934272⟩,
  ⟨0.4915114, 1, 28046379, 18324066⟩,
  ⟨0.4931826, 1, 28676006, 18727011⟩,
  ⟨0.4948361, 1, 29325449, 19142533⟩,
  ⟨0.4964718, 1, 29995472, 19571117⟩,
  ⟨0.4980896, 1, 30686875, 20013269⟩,
  ⟨0.4996893, 1, 31398478, 20468208⟩,
  ⟨0.5012709, 1, 32135023, 20939008⟩,
  ⟨0.5028342, 1, 32893379, 21423615⟩,
  ⟨0.5043792, 1, 33678635, 21925327⟩,
  ⟨0.5059057, 1, 34487443, 22441949⟩,
  ⟨0.5074136, 1, 35322872, 22975461⟩,
  ⟨0.5089027, 1, 36183458, 23524897⟩,
  ⟨0.5103730, 1, 37075057, 24094045⟩,
  ⟨0.5118243, 1, 37993769, 24680357⟩,
  ⟨0.5132564, 1, 38940318, 25284284⟩,
  ⟨0.5146693, 1, 39921204, 25910033⟩,
  ⟨0.5160628, 1, 40932006, 26554713⟩,
  ⟨0.5174368, 1, 41976583, 27220813⟩,
  ⟨0.5187910, 1, 43049606, 27904862⟩,
  ⟨0.5201254, 1, 72774971, 0⟩,
  ⟨0.5214398, 1, 16680156, 57969901⟩,
  ⟨0.5227339, 1, 46482281, 30092360⟩,
  ⟨0.5240078, 1, 47703543, 30870371⟩,
  ⟨0.5252610, 1, 48948746, 31663347⟩,
  ⟨0.5264936, 1, 50241372, 32486466⟩,
  ⟨0.5277053, 1, 51566260, 33329906⟩,
  ⟨0.5288958, 1, 52922763, 34193245⟩,
  ⟨0.5300651, 1, 54324294, 35085138⟩,
  ⟨0.5312128, 1, 55752184, 35993517⟩,
  ⟨0.5323388, 1, 57219753, 36926979⟩,
  ⟨0.5334429, 1, 58721503, 37881969⟩,
  ⟨0.5345247, 1, 60244662, 38850250⟩,
  ⟨0.5355841, 1, 61803379, 39840950⟩,
  ⟨0.5366208, 1, 63383809, 40845148⟩,
  ⟨0.5376345, 1, 64981854, 41860216⟩,
  ⟨0.5386249, 1, 66592583, 42882994⟩,
  ⟨0.5395918, 1, 68217404, 43914408⟩,
  ⟨0.5405347, 1, 69827882, 44936183⟩,
  ⟨0.5414535, 1, 71445062, 45961894⟩,
  ⟨0.5423478, 1, 73037266, 46971199⟩,
  ⟨0.5432171, 1, 74583088, 47950387⟩,
  ⟨0.5440611, 1, 76084957, 48901078⟩,
  ⟨0.5448793, 1, 77508604, 49801319⟩,
  ⟨0.5456714, 1, 79542500, 49962623⟩,
  ⟨0.5464369, 1, 81890023, 49614892⟩,
  ⟨0.5471752, 1, 82675936, 50572665⟩,
  ⟨0.5478857, 1, 83276153, 51409612⟩,
  ⟨0.5485680, 1, 83684332, 52117726⟩,
  ⟨0.5492214, 1, 83831151, 52649308⟩,
  ⟨0.5498450, 1, 83649948, 52957027⟩,
  ⟨0.5504383, 1, 83151997, 53042582⟩,
  ⟨0.5510002, 1, 135026531, 0⟩,
  ⟨0.5515299, 1, 28009620, 105074479⟩,
  ⟨0.5520262, 1, 78850276, 51325587⟩,
  ⟨0.5524878, 1, 76250387, 49924617⟩,
  ⟨0.5529134, 1, 72957860, 48026906⟩,
  ⟨0.5533012, 1, 68833941, 45534856⟩,
  ⟨0.5536490, 1, 63754237, 42360105⟩,
  ⟨0.5539542, 1, 57599359, 38418177⟩,
  ⟨0.5542134, 1, 83766391, 0⟩,
  ⟨0.5544215, 1, 7581804, 61193311⟩,
  ⟨0.5545704, 1, 29932815, 20120327⟩,
  ⟨0.5546400, 1, 14123613, 9501962⟩
]

def ambient : Bool :=
  let j : Rat := 0.30
  decide (nu = 0.1386505 ∧ t = 1.138651 ∧ c = 1.861350 ∧
    1 < t ∧ t < A ∧ A < 2 ∧ 3-t < c ∧ c ≤ 2 ∧ 3/2 < c ∧
    2 < bmin ∧ bmin < (c*A-t)/(c-1) ∧ bmin < bmid ∧ bmid < bend ∧
    0 < nu ∧ nu < cap ∧ cap < (bmin-t)/c ∧
    (c-1)/c < sigma ∧ sigma < 2/3 ∧
    2*bmid/3-A = 0 ∧ 2*bend/3-A = cap+sigma*(bend-bmin) ∧
    0 < first ∧ last+nu < 1 ∧ (A+last)/2+nu < A ∧
    nu < first-last/2 ∧ first-last/2-nu = 4059/2000000 ∧
    2*nu < j ∧ j < bmin-t ∧ t+2*j+nu < A+first ∧
    last < min x₁ x₂ ∧ max x₁ x₂ + nu < 1 ∧
    0 < lam₂ ∧ lam₂ < min 1 (bmin/t) ∧
    2*x₂-lam₂*t-max 2 (c*lam₂)*nu = 1138651/1000000000000 ∧
    2*t/(3-c) = 1138651/569325)

def increasing (prev : Rat) : List Scale → Bool
  | [] => true
  | row :: rest => decide (prev < row.s) && increasing row.s rest

def sizes : Bool :=
  decide (scales.length = 100 ∧
    (scales.map Scale.s).head? = some first ∧
    (scales.map Scale.s).getLast? = some last ∧
    (scales.filter (fun row => row.single > 0)).length = 97 ∧
    (scales.filter (fun row => row.blend > 0)).length = 94 ∧
    (scales.map (fun row => row.single+row.blend)).sum = 10000000000)

def admissible (K L G rate : Rat) : Bool :=
  decide (0 < K ∧ K ≤ 1 ∧ 0 ≤ G ∧ G ≤ L ∧ L ≤ 1 ∧
    0 < 1-L+G ∧ 0.104688858181 ≤ L+K-1-2*mu ∧
    0.107963853895 ≤ 1-K*sigma-rate)

def rowCheck (row : Scale) : Bool :=
  let b := if row.pivot = 0 then bmin else bmid
  let l := 2*row.s/b
  let l₁ := 2*x₁/b
  let a := row.s/x₁
  let a₂ := row.s/x₂
  let z := a₂*lam₂
  let d := l+(2*c/3-1)*z
  let w₂ := (l-1/3)/d
  let w₁ := ((1-c*z*w₂)/3-(1-a₂)*w₂)/(1-a)
  let w₀ := 1-w₁-w₂
  let K := w₀+w₁*a+w₂*a₂
  let rate := w₀*l+w₁*a*l₁
  let L := 2*(1-K)+rate+w₂*z
  let G := 3*(1-K)+c*w₂*z
  decide (row.pivot ≤ 1 ∧ first ≤ row.s ∧ row.s ≤ last ∧
    0 < l ∧ l < 1 ∧ 0 < l₁ ∧ l₁ ≤ 1 ∧ a*l₁ = l ∧
    0 < d ∧ a < 1 ∧ 0 < A+row.s-last/2) &&
  (row.single == 0 || admissible 1 l 0 l) &&
  (row.blend == 0 || (decide (0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧
    w₀+w₁+w₂ = 1 ∧ rate = (1-w₂)*l ∧ L = 1 ∧ G = 1) &&
    admissible K L G rate))

def contacts : Bool :=
  let R₀ : Rat := 1.2
  let R : Rat := 1.72
  let tc : Rat := 1.56
  let tc' : Rat := 1.57
  let delta := nu+0.0001
  let d₀ : Rat := 1.32
  let c₀ : Rat := 2.0000001
  let c₁ : Rat := 100000000
  let z := 1-c₀/c₁
  let ub : Rat := 1.0000001
  decide (1-A/2 < nu ∧ nu < 1/2 ∧ 1 < R₀ ∧ R₀ < R ∧ R < A ∧
    R+nu < 2 ∧ 2 < c₀ ∧ c₀ < 3 ∧ c₀ < c₁ ∧ c₀ < 3*z ∧
    1 < ub ∧ ub < min R t ∧ 1+2*nu < tc ∧ tc < tc' ∧ tc' < R ∧
    1+nu < t ∧ nu < delta ∧ t+4*delta < R ∧
    t+delta < tc-2*nu ∧ t+delta < d₀ ∧ d₀ < tc-nu ∧
    c₀+0.000000638 < (3-(3-c)*ub/t)*z ∧
    c₀+0.000000738 < (3-(3-c)/t)*z)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem ambient_conditions : ambient = true := by decide +kernel
theorem scale_order : increasing 0 scales = true := by decide +kernel
theorem weights_and_counts : sizes = true := by decide +kernel
theorem integer_transfer : contacts = true := by decide +kernel
theorem bad_pivot : rowCheck ⟨first, 2, 1, 0⟩ = false := by decide +kernel
theorem repeated_scale :
    increasing 0 [⟨first, 0, 1, 0⟩, ⟨first, 0, 1, 0⟩] = false := by decide +kernel

#print axioms ambient_conditions
#print axioms scale_order
#print axioms weights_and_counts
#print axioms integer_transfer
#print axioms bad_pivot
#print axioms repeated_scale

theorem scales_1_to_10 :
    ((scales.drop 0).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_1_to_10
theorem scales_11_to_20 :
    ((scales.drop 10).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_11_to_20
theorem scales_21_to_30 :
    ((scales.drop 20).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_21_to_30
theorem scales_31_to_40 :
    ((scales.drop 30).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_31_to_40
theorem scales_41_to_50 :
    ((scales.drop 40).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_41_to_50
theorem scales_51_to_60 :
    ((scales.drop 50).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_51_to_60
theorem scales_61_to_70 :
    ((scales.drop 60).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_61_to_70
theorem scales_71_to_80 :
    ((scales.drop 70).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_71_to_80
theorem scales_81_to_90 :
    ((scales.drop 80).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_81_to_90
theorem scales_91_to_100 :
    ((scales.drop 90).take 10).all rowCheck = true := by decide +kernel
#print axioms scales_91_to_100

end Multiscale
