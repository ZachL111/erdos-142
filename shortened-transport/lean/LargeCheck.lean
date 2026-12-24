import LargeData

namespace Shorter

set_option maxHeartbeats 12000000

theorem large_inputs : large.environment = true := by decide +kernel
#print axioms large_inputs

-- Cut 0
theorem large_01 : large.Pass 0 := by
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
  decide +kernel
#print axioms large_01

-- Cut 12/25
theorem large_02 : large.Pass 597417700493045720969689807265455331624938431711009544595866487301086335609814890531454545882352996589152390032953211874535992608548386430218360208000000000000 := by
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
  decide +kernel
#print axioms large_02

-- Cut 497/1000
theorem large_03 : large.Pass 618576244052174423587366321272773541286655001167441132633636758726333143329329167904443561049019665218351537179953638128425809013434475116288593798700000000000 := by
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
  decide +kernel
#print axioms large_03

-- Cut 51/100
theorem large_04 : large.Pass 634756306773861078530295420219546289851497083692947641133108142757404231585428321189670455000000058875974414410012787616694492146582660582107007721000000000000 := by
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
  decide +kernel
#print axioms large_04

-- Cut 521/1000
theorem large_05 : large.Pass 648447129076826709635850811636046307867901922752991609863430083091387460109819912431016288343137315047809156681601298722152608643861894437799511809100000000000 := by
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
  decide +kernel
#print axioms large_05

-- Cut 53/100
theorem large_06 : large.Pass 659648710961071316904032495522273595335869518347573038824602579728282828902503941628481061078431433733855763994719171444800158505272176683366106063000000000000 := by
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
  decide +kernel
#print axioms large_06

-- Cut 539/1000
theorem large_07 : large.Pass 670850292845315924172214179408500882803837113942154467785775076365178197695187970825945833813725552419902371307837044167447708366682458928932700316900000000000 := by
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
  decide +kernel
#print axioms large_07

-- Cut 547/1000
theorem large_08 : large.Pass 680807254520200019521709009529591804997586087804004626862372851153529636622018219001470076245098102363054911141719597698689974910158265369436339653700000000000 := by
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
  decide +kernel
#print axioms large_08

-- Cut 277/500
theorem large_09 : large.Pass 689519595985723602952516985885546361917116439933123516054395904093337145682994686155053788372549083563313383496366832038526958135699596004877024073400000000000 := by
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
  decide +kernel
#print axioms large_09

-- Cut 14/25
theorem large_10 : large.Pass 696987317241886674464638108476364553562428170329511135361844235184600724878117372286696970196078496020677788371778747186958658043306450835254753576000000000000 := by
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
  decide +kernel
#print axioms large_10

-- Cut 113/200
theorem large_11 : large.Pass 703210418288689234058072377302046379933521278993167484784717844427320374207386277396399621715686339735148125767955343143985074632978829860569528161500000000000 := by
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
  decide +kernel
#print axioms large_11

-- Cut 569/1000
theorem large_12 : large.Pass 708188899126131281732819792362591841030395765924092564323016731821496093670801401484161742931372614706724395684896619909606207904716733080821347829900000000000 := by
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
  decide +kernel
#print axioms large_12

-- Cut 573/1000
theorem large_13 : large.Pass 713167379963573329407567207423137302127270252855017643861315619215671813134216525571923864147058889678300665601837896675227341176454636301073167498300000000000 := by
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
  decide +kernel
#print axioms large_13

-- Cut 577/1000
theorem large_14 : large.Pass 718145860801015377082314622483682763224144739785942723399614506609847532597631649659685985362745164649876935518779173440848474448192539521324987166700000000000 := by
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
  decide +kernel
#print axioms large_14

-- Cut 29/50
theorem large_15 : large.Pass 721879721429096912838375183779091859046800604984136533053338672155479322195192992725507576274509870878559137956485131015064324401995966936513851918000000000000 := by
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
  decide +kernel
#print axioms large_15

-- Cut 583/1000
theorem large_16 : large.Pass 725613582057178448594435745074500954869456470182330342707062837701111111792754335791329167186274577107241340394191088589280174355799394351702716669300000000000 := by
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
  decide +kernel
#print axioms large_16

-- Cut 293/500
theorem large_17 : large.Pass 729347442685259984350496306369910050692112335380524152360787003246742901390315678857150758098039283335923542831897046163496024309602821766891581420600000000000 := by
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
  decide +kernel
#print axioms large_17

-- Cut 589/1000
theorem large_18 : large.Pass 733081303313341520106556867665319146514768200578717962014511168792374690987877021922972349009803989564605745269603003737711874263406249182080446171900000000000 := by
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
  decide +kernel
#print axioms large_18

-- Cut 74/125
theorem large_19 : large.Pass 736815163941423055862617428960728242337424065776911771668235334338006480585438364988793939921568695793287947707308961311927724217209676597269310923200000000000 := by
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
  decide +kernel
#print axioms large_19

-- Cut 119/200
theorem large_20 : large.Pass 740549024569504591618677990256137338160079930975105581321959499883638270182999708054615530833333402021970150145014918886143574171013104012458175674500000000000 := by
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
  decide +kernel
#print axioms large_20

-- Cut 299/500
theorem large_21 : large.Pass 744282885197586127374738551551546433982735796173299390975683665429270059780561051120437121745098108250652352582720876460359424124816531427647040425800000000000 := by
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
  decide +kernel
#print axioms large_21

-- Cut 301/500
theorem large_22 : large.Pass 749261366035028175049485966612091895079610283104224470513982552823445779243976175208199242960784383222228622499662153225980557396554434647898860094200000000000 := by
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
  decide +kernel
#print axioms large_22

-- Cut 303/500
theorem large_23 : large.Pass 754239846872470222724233381672637356176484770035149550052281440217621498707391299295961364176470658193804892416603429991601690668292337868150679762600000000000 := by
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
  decide +kernel
#print axioms large_23

-- Cut 61/100
theorem large_24 : large.Pass 759218327709912270398980796733182817273359256966074629590580327611797218170806423383723485392156933165381162333544706757222823940030241088402499431000000000000 := by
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
  decide +kernel
#print axioms large_24

-- Cut 307/500
theorem large_25 : large.Pass 764196808547354318073728211793728278370233743896999709128879215005972937634221547471485606607843208136957432250485983522843957211768144308654319099400000000000 := by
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
  decide +kernel
#print axioms large_25

-- Cut 619/1000
theorem large_26 : large.Pass 770419909594156877667162480619410104741326852560656058551752824248692586963490452581188258127451051851427769646662579479870373801440523333969093684900000000000 := by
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
  decide +kernel
#print axioms large_26

-- Cut 5/8
theorem large_27 : large.Pass 777887630850319949179283603210228296386638582957043677859201155339956166158613138712831439950980464308792174522074494628302073709047378164346823187500000000000 := by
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
  decide +kernel
#print axioms large_27

-- Cut 79/125
theorem large_28 : large.Pass 786599972315843532610091579566182853306168935086162567051224208279763675219589605866415152078431445509050646876721728968139056934588708799787507607200000000000 := by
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
  decide +kernel
#print axioms large_28

-- Cut 16/25
theorem large_29 : large.Pass 796556933990727627959586409687273775499917908948012726127821983068115114146419854041939394509803995452203186710604282499381323478064515240291146944000000000000 := by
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
  decide +kernel
#print axioms large_29

-- Cut 13/20
theorem large_30 : large.Pass 809003136084332747146454947338637428242104126275325424973569201553554412804957664261344697549019682881143861502957474413434156657409273290920696115000000000000 := by
  refine ⟨2887518885716387651353500735116367436187202419936546132213354688621917288780771970902030305098039483514236551825940524060257297607983867746055407672000000000000, ?_, ?_⟩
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
#print axioms large_30

theorem large_checked : large.environment = true ∧
    ∀ s ∈ large.cuts, large.Pass s := by
  refine ⟨large_inputs, ?_⟩
  refine Table.consPass large_01 ?_
  refine Table.consPass large_02 ?_
  refine Table.consPass large_03 ?_
  refine Table.consPass large_04 ?_
  refine Table.consPass large_05 ?_
  refine Table.consPass large_06 ?_
  refine Table.consPass large_07 ?_
  refine Table.consPass large_08 ?_
  refine Table.consPass large_09 ?_
  refine Table.consPass large_10 ?_
  refine Table.consPass large_11 ?_
  refine Table.consPass large_12 ?_
  refine Table.consPass large_13 ?_
  refine Table.consPass large_14 ?_
  refine Table.consPass large_15 ?_
  refine Table.consPass large_16 ?_
  refine Table.consPass large_17 ?_
  refine Table.consPass large_18 ?_
  refine Table.consPass large_19 ?_
  refine Table.consPass large_20 ?_
  refine Table.consPass large_21 ?_
  refine Table.consPass large_22 ?_
  refine Table.consPass large_23 ?_
  refine Table.consPass large_24 ?_
  refine Table.consPass large_25 ?_
  refine Table.consPass large_26 ?_
  refine Table.consPass large_27 ?_
  refine Table.consPass large_28 ?_
  refine Table.consPass large_29 ?_
  refine Table.consPass large_30 ?_
  intro x hx
  cases hx
#print axioms large_checked

end Shorter
