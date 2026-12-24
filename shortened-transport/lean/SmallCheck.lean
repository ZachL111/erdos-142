import SmallData

namespace Shorter

set_option maxHeartbeats 12000000

theorem small_inputs : small.environment = true := by decide +kernel
#print axioms small_inputs

-- Cut 0
theorem small_01 : small.Pass 0 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_01

-- Cut 23/50
theorem small_02 : small.Pass 7480775354747620119727341290236234690682028596543491557463698795271320842032280179710570057265908461763736275615828549955004700626977898682000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_02

-- Cut 12/25
theorem small_03 : small.Pass 7806026457127951429280703955029114459842116796393208581701250916804856530816292361437116581494861003579550896294777617344352731089020416016000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_03

-- Cut 497/1000
theorem small_04 : small.Pass 8082489894151233042401062220103062263628191766265468052303170220108361866282702715904681127089470664122993323871884324625298556981756555749900000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_04

-- Cut 51/100
theorem small_05 : small.Pass 8293903110698448393610747952218434113582249096167784118057579099105160063992310634026936367838289816303272827313201218428374776782084192017000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_05

-- Cut 521/1000
theorem small_06 : small.Pass 8472791217007630613865097417854517986620297606085128481388232765948604692823517333976536956164213714301970868686623205492516193536207576550700000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_06

-- Cut 53/100
theorem small_07 : small.Pass 8619154213078779703164110617011313882742337296017501142295131220638695752776322815753482892067242358119087447992150285817722807244126709351000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_07

-- Cut 539/1000
theorem small_08 : small.Pass 8765517209149928792463123816168109778864376985949873803202029675328786812729128297530428827970271001936204027297677366142929420952045842151300000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_08

-- Cut 547/1000
theorem small_09 : small.Pass 8895617650102061316284468882085261686528412265889760612897050523942201088242733170221047437661852018662529875569256993098668633136862849084900000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_09

-- Cut 277/500
theorem small_10 : small.Pass 9009455535935177274628145814762769605734443135837161571380193766478938579317137433825338721141985408298064992806889166684940443798577730151800000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_10

-- Cut 14/25
theorem small_11 : small.Pass 9107030866649276667494154614200633536482469595792076678651459402938999285952341088343302678410671170842809379010573886901744852937190485352000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_11

-- Cut 113/200
theorem small_12 : small.Pass 9188343642244359494882495280398853478772491645754505934710847433322383208148344133774939309467909306296763034180311153749081860552701114685500000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_12

-- Cut 569/1000
theorem small_13 : small.Pass 9253393862720425756793167813357429432604509285724449339558357857629090345905146570120248614313699814659925958316100967226951466645109618152300000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_13

-- Cut 573/1000
theorem small_14 : small.Pass 9318444083196492018703840346316005386436526925694392744405868281935797483661949006465557919159490323023088882451890780704821072737518121619100000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_14

-- Cut 577/1000
theorem small_15 : small.Pass 9383494303672558280614512879274581340268544565664336149253378706242504621418751442810867224005280831386251806587680594182690678829926625085900000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_15

-- Cut 29/50
theorem small_16 : small.Pass 9432281969029607977047517278993513305642557795641793702889011524472534974736353270069849202639623712658623999689522954291092883399233002686000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_16

-- Cut 583/1000
theorem small_17 : small.Pass 9481069634386657673480521678712445271016571025619251256524644342702565328053955097328831181273966593930996192791365314399495087968539380286100000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_17

-- Cut 293/500
theorem small_18 : small.Pass 9529857299743707369913526078431377236390584255596708810160277160932595681371556924587813159908309475203368385893207674507897292537845757886200000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_18

-- Cut 589/1000
theorem small_19 : small.Pass 9578644965100757066346530478150309201764597485574166363795909979162626034689158751846795138542652356475740578995050034616299497107152135486300000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_19

-- Cut 74/125
theorem small_20 : small.Pass 9627432630457806762779534877869241167138610715551623917431542797392656388006760579105777117176995237748112772096892394724701701676458513086400000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_20

-- Cut 119/200
theorem small_21 : small.Pass 9676220295814856459212539277588173132512623945529081471067175615622686741324362406364759095811338119020484965198734754833103906245764890686500000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_21

-- Cut 299/500
theorem small_22 : small.Pass 9725007961171906155645543677307105097886637175506539024702808433852717094641964233623741074445681000292857158300577114941506110815071268286600000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_22

-- Cut 301/500
theorem small_23 : small.Pass 9790058181647972417556216210265681051718654815476482429550318858159424232398766669969050379291471508656020082436366928419375716907479771753400000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_23

-- Cut 303/500
theorem small_24 : small.Pass 9855108402124038679466888743224257005550672455446425834397829282466131370155569106314359684137262017019183006572156741897245322999888275220200000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_24

-- Cut 61/100
theorem small_25 : small.Pass 9920158622600104941377561276182832959382690095416369239245339706772838507912371542659668988983052525382345930707946555375114929092296778687000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_25

-- Cut 307/500
theorem small_26 : small.Pass 9985208843076171203288233809141408913214707735386312644092850131079545645669173979004978293828843033745508854843736368852984535184705282153800000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_26

-- Cut 619/1000
theorem small_27 : small.Pass 10066521618671254030676574475339628855504729785348741900152238161462929567865177024436614924886081169199462510013473635700321542800215911487300000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_27

-- Cut 5/8
theorem small_28 : small.Pass 10164096949385353423542583274777492786252756245303657007423503797922990274500380678954578882154766931744206896217158355917125951938828666687500000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_28

-- Cut 79/125
theorem small_29 : small.Pass 10277934835218469381886260207455000705458787115251057965906647040459727765574784942558870165634900321379742013454790529503397762600543547754400000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_29

-- Cut 16/25
theorem small_30 : small.Pass 10408035276170601905707605273372152613122822395190944775601667889073142041088389815249488775326481338106067861726370156459136974785360554688000000000000 := by
  refine ⟨0, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_30

-- Cut 13/20
theorem small_31 : small.Pass 10570660827360767560484286605768592497702866495115803287720443949839909885480395906112762037440957609013975172065844690153810990016381813355000000000000 := by
  refine ⟨69668786129866966506330282798634846554090892407809386591683664432483344537535409325826265489841634456947491749430890234798348124969507212942800000000000, ?_, ?_⟩
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  refine Table.splitRows _ _ ?_ ?_
  · decide +kernel
  decide +kernel
#print axioms small_31

theorem small_checked : small.environment = true ∧
    ∀ s ∈ small.cuts, small.Pass s := by
  refine ⟨small_inputs, ?_⟩
  refine Table.consPass small_01 ?_
  refine Table.consPass small_02 ?_
  refine Table.consPass small_03 ?_
  refine Table.consPass small_04 ?_
  refine Table.consPass small_05 ?_
  refine Table.consPass small_06 ?_
  refine Table.consPass small_07 ?_
  refine Table.consPass small_08 ?_
  refine Table.consPass small_09 ?_
  refine Table.consPass small_10 ?_
  refine Table.consPass small_11 ?_
  refine Table.consPass small_12 ?_
  refine Table.consPass small_13 ?_
  refine Table.consPass small_14 ?_
  refine Table.consPass small_15 ?_
  refine Table.consPass small_16 ?_
  refine Table.consPass small_17 ?_
  refine Table.consPass small_18 ?_
  refine Table.consPass small_19 ?_
  refine Table.consPass small_20 ?_
  refine Table.consPass small_21 ?_
  refine Table.consPass small_22 ?_
  refine Table.consPass small_23 ?_
  refine Table.consPass small_24 ?_
  refine Table.consPass small_25 ?_
  refine Table.consPass small_26 ?_
  refine Table.consPass small_27 ?_
  refine Table.consPass small_28 ?_
  refine Table.consPass small_29 ?_
  refine Table.consPass small_30 ?_
  refine Table.consPass small_31 ?_
  intro x hx
  cases hx
#print axioms small_checked

end Shorter
