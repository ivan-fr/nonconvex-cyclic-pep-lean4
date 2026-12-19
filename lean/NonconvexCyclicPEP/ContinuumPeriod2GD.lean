import NonconvexCyclicPEP.Genus0Period2

/-!
# Continuum Theorem I: Zero-Gap Period-2 Cyclic GD Dominance on `q ∈ [-0.050176, 0)`

100% pure-kernel Lean 4.37.0 proof (zero Mathlib, zero `native_decide`) certifying all
13 exact univariate polynomials on `s = √(-q) ∈ (0, 28/125]` (12 exact rational Bernstein
certificates + 1 degree-24 order-2 vanishing-margin two-regime asymptotic/Bernstein
certificate), proving that explicit polynomial stepsizes `(h0(s), h1(s))` yield a strictly
valid PSD period-2 Lyapunov certificate beating optimal constant-stepsize GD for EVERY
`q ∈ [-0.050176, 0)`.
-/

namespace NonconvexCyclicPEP.ContinuumPeriod2GD

def domainBNum : Int := 28
def domainBDen : Int := 125

def h1Den : Int := 16900
def h1Poly : List Int := [23900, 0, 4901, 0, -2028]
def h0Den : Int := 10
def h0Poly : List Int := [34, -72, 75]
def t0Den : Int := 20
def t0Poly : List Int := [20, -17, -12]

def poly_D_pos : List Int := [2400, 1216800, 407710, -2937600, 4067964, -2073672, 2237477, -206856, 146523, 146016, -152100]
def leaves_D_pos : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 3103365772705078125000000000000000, bs := [25145709514617919921875, 310720503330230712890625, 601058373451232910156250, 893276562309265136718750, 1185003290724151611328125, 1474329135965697021484375, 1759772511793960523437500, 2040258739413574443187500, 2315112414514715106772375, 2584063209023098399723293, 2847265390014170734753038] }
  ]
theorem check_D_pos : bernCoverOk poly_D_pos 0 1 28 125 leaves_D_pos = true := by decide
theorem pos_D_pos {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_D_pos s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_D_pos hlo hsB

def poly_den_h1_pos : List Int := [9900, 0, 18999, 0, 6929, 0, -2028]
def leaves_den_h1_pos : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 1378699218750000000000, bs := [28324127197265625, 28324127197265625, 28505953564453125, 28869606298828125, 29418412706190625, 30159027398140625, 31100699336925741] }
  ]
theorem check_den_h1_pos : bernCoverOk poly_den_h1_pos 0 1 28 125 leaves_den_h1_pos = true := by decide
theorem pos_den_h1_pos {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_den_h1_pos s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_den_h1_pos hlo hsB

def poly_M_c1_pos : List Int := [4752000000, 2409264000000, 816385320000, -1192851360000, 9607111098000, -13581921600000, 20451685145200, -12853573905600, 14264097979800, -2179103846400, 1706329523600, 1109251915200, -1282418677800, 286249766400, -270209908800, -59224089600, 61691760000]
def leaves_M_c1_pos : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 2719293063041463661193847656250000000000000000000000000, bs := [90532381591401644982397556304931640625000, 733131226127170521067455410957336425781250, 1382233426099037387757562100887298583984375, 2037382871215758132166229188442230224609375, 2698376637958010133588686585426330566406250, 3365231581907818224281072616577148437500000, 4038157076475670863736309111118316650390625, 4717533292319827929910061180591583251953125, 5403894545589701573247674505233764648437500, 6097917371810147780169814115226745605468750, 6800413107047098983287915789711151123046875, 7512324880592927399482553851296815185546875, 8234729045548433701640309044537479386718750, 8968841197074623147162053929344377117687500, 9716027054230766750230403419964430451201125, 10477818611241555809473617527058827660105505, 11255936098043504310025636956218987165880528] }
  ]
theorem check_M_c1_pos : bernCoverOk poly_M_c1_pos 0 1 28 125 leaves_M_c1_pos = true := by decide
theorem pos_M_c1_pos {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_M_c1_pos s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_M_c1_pos hlo hsB

def poly_S11_num : List Int := [80782000000000, 0, 19212557820000000, -290815200000000, 103871180639400000, -68876457912000000, 498944586081642000, -304209657091440000, 1415780158509615400, -1177250584907023200, 2881201999313693290, -2591768911507214400, 4022655101938164666, -2596203130096576728, 3058594404717814755, -846619944714339120, 730003263354565616, 274869348258245832, -363902996524361307, 169219300465028736, -167056880379410736, -16764158542540032, 21702689867630304, -9337075711322112, 9151010796784896, 1217879440607232, -1268624417299200]
def leaves_S11_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 5804911240853298713536524564842693507671356201171875000000000000000000000000000000000000000000, bs := [11091783140455176664865454190002369561085515670129097998142242431640625, 11091783140455176664865454190002369561085515670129097998142242431640625, 11499055214166551166871937527010072432887000104528851807117462158203125, 12313426748161194840800014668920348004377274264697916805744171142578125, 13537126906208952371649711422275930150505018900730647146701812744140625, 15174705551134095470856966007301702692444678177707828581333160400390625, 17232989756061950728161968994685271372446777604636736214160919189453125, 19721076108246222358747092217541585501550116532598622143268585205078125, 22650357797362855894996493372708885605248951833345927298069000244140625, 26034586195400141501155155023923911077332604691036976873874664306640625, 29889967300753842477848623323555759204310788845759816467761993408203125, 34235294055255827130096435999863391642958276861463673412799835205078125, 39092116167661685203121337563944969141782392762252129614353179931640625, 44484949707055291344450663882566645507871794854872860014438629150390625, 50441529380278300969332163026152493341909606397268362343311309814453125, 56993107094212942533943731083110807025521024977569468319416046142578125, 64174801142282225866753403774397131438046989863058842718601226806640625, 72026001161645211494366645966826370672524917146099309790134429931640625, 80590834901693859345725492456088612571275328831372129358386993408203125, 89918703846435113766167953203935072658524778831840233960382843017578125, 100064895867209322673083600883558538563218947692103702946297515869140625, 111091284376146061520968813020359615308934073576813262234320941650390625, 123067124938238358937783158828517039670933537666368820790226150789453125, 136069962020937715226918718669097225124164831530341769828690460487678125, 150186660562866881436695005505017798397210451020111714658180694362187025, 165514579385716438745344628013806112265987597617516883908194823502849265, 182162906225896002345903257063257892663758980890412817333191609935919349] }
  ]
theorem check_S11_num : bernCoverOk poly_S11_num 0 1 28 125 leaves_S11_num = true := by decide
theorem pos_S11_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_S11_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_S11_num hlo hsB

def poly_lam01_num : List Int := [239000, 0, 1100610, -1720800, 2800464, -2073672, 2237477, -206856, 146523, 146016, -152100]
def leaves_lam01_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 4137821030273437500000000000000000, bs := [3338791429996490478515625, 3338791429996490478515625, 3355935280323028564453125, 3387971415424346923828125, 3433117292772125244140625, 3489994563610543212890625, 3557583046343312517578125, 3635192821139435113703125, 3722454052654497665149625, 3819324725697332290125849, 3926116670448937851415509] }
  ]
theorem check_lam01_num : bernCoverOk poly_lam01_num 0 1 28 125 leaves_lam01_num = true := by decide
theorem pos_lam01_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_lam01_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_lam01_num hlo hsB

def poly_lam02_num : List Int := [169000, 0, 574600, -1216800, 1267500]
def leaves_lam02_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 90037500000, bs := [24755859375, 24755859375, 25459744375, 26366679495, 27443275743] }
  ]
theorem check_lam02_num : bernCoverOk poly_lam02_num 0 1 28 125 leaves_lam02_num = true := by decide
theorem pos_lam02_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_lam02_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_lam02_num hlo hsB

def poly_lam12_num : List Int := [8078200000, 0, 29179778000, -29081520000, 75289296600, -76172176800, 109311116510, -61490268000, 67444975984, -9149472072, 6217943485, 6681387960, -7454684133, 1135128384, -1042590744, -296120448, 308458800]
def leaves_lam12_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 815787918912439098358154296875000000000000000000000000000, bs := [46170371525988684879848733544349670410156250, 46170371525988684879848733544349670410156250, 46240105680890110306791029870510101318359375, 46376238022524130428791977465152740478515625, 46576027837229912099428474903106689453125000, 46837273457276826718356460332870483398437500, 47158265907752198466554470360279083251953125, 47537751539623444646812073886394500732421875, 47974902969530561009662672598838806152343750, 48469297830221913630753368143913269042968750, 49020905013824619246199522697472381591796875, 49630078265374650786466453100721514892578125, 50297557158504655499017480538608222007812500, 51024475661099852342956030196834592627750000, 51812378677871372322729475391098264215362625, 52663247140148068922646890722550284505056695, 53579532400485611255601445665203293038477042] }
  ]
theorem check_lam12_num : bernCoverOk poly_lam12_num 0 1 28 125 leaves_lam12_num = true := by decide
theorem pos_lam12_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_lam12_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_lam12_num hlo hsB

def poly_lam20_num : List Int := [405600, -1216800, 1267500]
def leaves_lam20_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 1225, bs := [633750, 420810, 307242] }
  ]
theorem check_lam20_num : bernCoverOk poly_lam20_num 0 1 28 125 leaves_lam20_num = true := by decide
theorem pos_lam20_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_lam20_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_lam20_num hlo hsB

def poly_lam21_num : List Int := [5712100000, 0, 13742978000, -12045600000, 24998182610, -22949344800, 26812643984, -8121276072, 6312194785, 4213717560, -4884194133, 1135128384, -1042590744, -296120448, 308458800]
def leaves_lam21_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 22198310718705825805664062500000000000000000000000, bs := [696471403216492035426199436187744140625, 696471403216492035426199436187744140625, 697395341543378890492022037506103515625, 699197868060917244292795658111572265625, 701841298722974439896643161773681640625, 705294827342001801051199436187744140625, 709533874881962763771746158599853515625, 714539568111376730108184452056884765625, 720298341076636212781833322906494140625, 726801654844612184256892357672119140625, 734045833127577480206744923167978515625, 742032013580527725167566052138752265625, 750766216593736417023204525220057160625, 760259535107803058241076530115450795665, 770528450133167466604917090763952375721] }
  ]
theorem check_lam21_num : bernCoverOk poly_lam21_num 0 1 28 125 leaves_lam21_num = true := by decide
theorem pos_lam21_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_lam21_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_lam21_num hlo hsB

def poly_branch1_margin : List Int := [13344800000, 6745939200000, -33696195592000, 88472506752000, -214496794206400, 433379504937600, -752430882482840, 1107667138775040, -1425217099157096, 1510663564746144, -1371678903273630, 993657550181184, -555385314275496, 174814248680136, 15628739283729, -93458247480936, 58672398218733, -23971986687168, 3427131497400, 4997032560000, -1735080750000]
def leaves_branch1_margin : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 376584698951625896950006484985351562500000000000000000000000000000000, bs := [57281464467540121887623172369785606861114501953125, 381593068819185976536800808389671146869659423828125, 667708016640518220441435914835892617702484130859375, 919370426380341228167480949196033179759979248046875, 1139845983472598475806307760649360716342926025390625, 1331989605750545907271452961140312254428863525390625, 1498302582627482997452044786768965423107147216796875, 1640980923580252029946898075169883668422698974609375, 1761956343649411848698164535202272236347198486328125, 1862931060662268877342317230145902931690216064453125, 1945407370556516576163362369415930211544036865234375, 2010712795206899700365801490128664628887176513671875, 2060021454715981624202109015691569656815338134765625, 2094372197643348446407149214192176752887310791015625, 2114683923544315331105281065487616638815159326171875, 2121768448707898046370568817883117186572081615234375, 2116341195000817480275290211663465114937840750303125, 2099029920601896609456759167393369800589011595954925, 2070381657857791863261490906219975123544022105709215, 2030867975425596082074385659967204075973962963294443, 1980888637282013818239700519071748741194552185022417] }
  ]
theorem check_branch1_margin : bernCoverOk poly_branch1_margin 0 1 28 125 leaves_branch1_margin = true := by decide
theorem pos_branch1_margin {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_branch1_margin s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_branch1_margin hlo hsB

def poly_gd_a0 : List Int := [38016000000, 19274112000000, 6531082560000, -9607438080000, 44083295184000, -123613035552000, 178530043145600, -231576740001600, 283455539841600, -273844674185920, 155736545072640, -164551998954720, -3446093879040, -17429517235520, -19977632554880, 15192298236960, -1347592858560, 3216855133440, 1237783472640, -744249392640, -98706816000]
def leaves_gd_a0 : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 20594475723917041239453479647636413574218750000000000000000000000000000, bs := [8923937760627054238682376308133825659751892089843750, 59597625940571719027616381936240941286087036132812500, 110676186102011742118378379018395207822322845458984375, 162137383256328591496497892876504920423030853271484375, 213964359692484583459304303687531501054763793945312500, 266144579495300384385984671098412945866584777832031250, 318668909649599987987945687564206309616565704345703125, 371530817887219443561377064979751594364643096923828125, 424725670781926729405698211212875321507453918457031250, 478250118401949935745177882295444607734680175781250000, 532101554153990002511261750838477127254009246826171875, 586277640342849471780363182036554578959941864013671875, 640775891457200571364172231750324856079101562500000000, 695593308287827500508167315451422078602043151855468750, 750726056685837963278807097053351640013323394775390625, 806169185052504738375516271947983620258319576416015625, 861916374477678369890066306347485930323815054949218750, 917959714747058775469703957540418575165237815593687500, 974289498133958453298345286951341431330775131147655375, 1030894020867482115641798110215172186052510768966333487, 1087759379288442034739828705154917538180895619505790284] }
  ]
theorem check_gd_a0 : bernCoverOk poly_gd_a0 0 1 28 125 leaves_gd_a0 = true := by decide
theorem pos_gd_a0 {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_gd_a0 s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_gd_a0 hlo hsB

def poly_gd_u_vanishing_ord2 : List Int := [0, 0, 52747200000, 26548948800000, -89441855748000, -150830718192000, 140315589919800, -337784708314800, 483471051076320, -347847277991580, 231014378632820, -394066186560964, 209731896143780, 3570574321878, 354233183356312, 317886269046916, 123687584644348, 104084752315206, -19588227952644, -23480158585104, -13927313151648, -11078630937504, 1035878680512, 1843053668352, 177672268800]
def asymRNum_gd_u_vanishing_ord2 : Int := 7
def asymRDen_gd_u_vanishing_ord2 : Int := 4000
def leaves_gd_u_vanishing_ord2 : List BernLeaf := [
    { A := 7, B := 896, L := 4000, S := 127395742712571231129900808983791551803657707933410745482189907244929898395970581110456320000000000000000000000000000000000000000000000000000000000000000000000, bs := [650025706708393796206197779115998610388230329242487908726120878392098666872847487298212826201, 9125683127450381334585803880789380923724570188657072359594686418227106622681235905581670883688, 90737318349641902914549956820760406234687845874479744145918034790934550041648267998855179436944, 547086192461866119879966655613753504443391000863981100135437826744450470980124663971830151833472, 1635065937677062032283970075473888726634354065830622527879928244501280858421826970683160327438336, 3562773895452960236044265588132671991461938275210017288624592982318756244716151388080923283488768, 6485684133627024971736690492711933955250316516529198264968827508701191652128231939077846240067584, 10503027176117618917067803539103883249933476266042120542417129504992775198758373999706159387246592, 15654329779752556151308856493249370166133881498464284795261651721983048193515855207078903777591296, 21916075647276997873944277071336242454065554429546768821716072772685375707233274097461726384488448, 29198454845446293770135122397988163622647438005430958394713549642576464525638139066864221001089024, 37342175952320278927411530554941597703435977439275469705829497266562734461786144440354044863578112, 46115320618969897568283081155193626239959194719606827315683634306964162050824319511997607843987456, 55210225311296018252792996140490777395469408693074843056702736179863990640184074394094182468681728, 64240379496812136330995633843275455731153794028007468829748680392173378895442831063850150227083264, 72737333447542145408202744598069229526488572492691208666126901860886289880389759033567482617004032, 80147612125945920075242866158664574392603500785094120931073315502436303048586146610389710396194816, 85829634288500727769398557349711267914903982763359684734624001061706852230836359384467587997892608, 89050637972705793148621584270960325349653676432315219320404343499843829775854392809375688822882304, 88983614940428227531563523374382759128520697450192621815994796651238660554981910490450264800100352, 84704257483926588404219785452972052323462844570215212116007026404106634334761506546016302846181376, 75187921370753598707513720103101664430741087526522234573487682325469935480300805829763179990745088, 59306608809650810496121945127611394047770629695147264315329847132065521906724456654861849952518144, 35825975489032689391024831405570195952985352881146119727078163845650620603170977714098458509443072, 3402366477704521371155947815312163943865793438872740866777672086502608066224495751340673137115136] }
  ]
theorem check_reg1_gd_u_vanishing_ord2 : regime1Ord2Ok poly_gd_u_vanishing_ord2 7 4000 = true := by decide
theorem check_reg2_gd_u_vanishing_ord2 : bernCoverOk poly_gd_u_vanishing_ord2 7 4000 28 125 leaves_gd_u_vanishing_ord2 = true := by decide
theorem pos_gd_u_vanishing_ord2 {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_gd_u_vanishing_ord2 s :=
  hybrid_ord2_sound check_reg1_gd_u_vanishing_ord2 (fun _ => check_reg2_gd_u_vanishing_ord2)
    (fun h => by cases h) (by decide) (by decide) hs0 hsB

def poly_gd_v : List Int := [38408000000, 19597248000000, -190054411120000, 663308477280000, -1375090647532000, 2728320018168000, -4019799363240600, 3272821033941200, -567269538221240, -3532438109793340, 7255079949765760, -6369825712862404, 559841182755780, 5610798588109318, -9689311420549178, 8642242983425156, -2737264464799512, -1987585236665754, 4278964954018356, -3790589190854544, 1475967833327052, 51977440874736, -431759450836818, 391473897340032, -86146065205200, -49970325600000, 17350807500000]
def leaves_gd_v : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 18575715970730555883316878607496619224548339843750000000000000000000000000000000000000000000, bs := [16875569581683144278444301533692595285174320451915264129638671875, 91058930600525560150495900380018809983084793202579021453857421875, 152350081453908765748649599414132893571149907074868679046630859375, 202008884214017458478651438624762448625915567390620708465576171875, 241193454575509049175280167076618198507276247255504131317138671875, 270970439137648805270648481868800416805243003182113170623779296875, 292324323589285538413693748827082430352675146423280239105224609375, 306165833655435504886761047888210640621764468960464000701904296875, 313339489653005368633769254263176406993807177059352397918701171875, 314630373786677309658569460378125330635157297365367412567138671875, 310770167085064078761680995377040535231571993790566921234130859375, 302442510296975955078643776577119343772574211470782756805419921875, 290287740277682073079226942163106384923585574142634868621826171875, 274907050510906061175190222353289634941814425401389598846435546875, 256866121527082724820464840758871108388983933292329311370849609375, 236698264164810254165848455886996521234636520461738109588623046875, 214907115934753369984078482530181954200248458033549785614013671875, 191968928221326484660597503329641701569630976032313518524169921875, 168334479720508774043283377640444115884952964544137682952880859375, 144430649372323409354862237195002957762453792606286659364013671875, 120661680102590974919969032317025578009543646896708574982763671875, 97410162929245662332753972619779227707543115703990727199641796875, 75037769393863836394428896623402936223364644722856219249413569375, 53885758822042543984809936071637636779058250795615334412636841355, 34275285564339552204909200915133695906577101210397123001013566819, 16507530086539937579065208788822575303484639889452537932029623075, 863676526660839688216567865127501701429031606742077991498618095] }
  ]
theorem check_gd_v : bernCoverOk poly_gd_v 0 1 28 125 leaves_gd_v = true := by decide
theorem pos_gd_v {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_gd_v s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_gd_v hlo hsB

/-! ### Exact Algebraic Identities Linking `(h0(s), h1(s), t0(s))` to All 13 Polynomials -/

private def pOne : List Int := [1]
private def pS2 : List Int := [0, 0, 1]
private def pQ : List Int := [0, 0, -1]
private def p1mS2 : List Int := [1, 0, -1]
private def p1pS2 : List Int := [1, 0, 1]

-- Scaled 2 - (1 - s^2)*h1(s) times h1Den:
def alg_den_h1 : List Int := ipolySub [2 * h1Den] (ipolyMul p1mS2 h1Poly)
-- Scaled D(s) times h0Den * h1Den:
def alg_D : List Int :=
  let t1 := ipolyMul (ipolyMul pQ (ipolySub pQ pOne)) (ipolyMul h0Poly h1Poly)
  let t2 := ipolyScale h1Den (ipolyMul p1mS2 h0Poly)
  let t3 := ipolyScale h0Den (ipolyMul p1pS2 h1Poly)
  let t4 := [2 * h0Den * h1Den]
  ipolyAdd (ipolyAdd (ipolySub t1 t2) t3) t4

-- Scaled factor C = (s^4*h0*h1 + s^2*h0 + s^2*h1 + 2) * h0Den * h1Den:
def alg_facC : List Int :=
  let s4 := ipolyMul pS2 pS2
  ipolyAdd (ipolyAdd (ipolyAdd (ipolyMul s4 (ipolyMul h0Poly h1Poly))
    (ipolyScale h1Den (ipolyMul pS2 h0Poly)))
    (ipolyScale h0Den (ipolyMul pS2 h1Poly))) [2 * h0Den * h1Den]

-- Scaled factor B = ((1-s^2)*h0^2*h1 - 2*h0^2 - 2*(1-s^2)*h0*h1 + 4*h0 + 2*h1) * h0Den^2 * h1Den:
def alg_facB : List Int :=
  let h0sq := ipolyMul h0Poly h0Poly
  let t1 := ipolyMul p1mS2 (ipolyMul h0sq h1Poly)
  let t2 := ipolyScale (2 * h1Den) h0sq
  let t3 := ipolyScale (2 * h0Den) (ipolyMul p1mS2 (ipolyMul h0Poly h1Poly))
  let t4 := ipolyScale (4 * h0Den * h1Den) h0Poly
  let t5 := ipolyScale (2 * h0Den * h0Den) h1Poly
  ipolyAdd (ipolyAdd (ipolySub (ipolySub t1 t2) t3) t4) t5

def poly_N_c1 : List Int := [22848800000, 11564467200000, -32063424952000, 86086804032000, -195282572010400, 406215661737600, -711527512192440, 1081959990963840, -1396688903197496, 1506305357053344, -1368266244226430, 995876054011584, -557950151631096, 175386748212936, 15088319466129, -93576695660136, 58795781738733, -23971986687168, 3427131497400, 4997032560000, -1735080750000]

theorem alg_id_den_h1 : ipolyEq (ipolyScale 1 alg_den_h1) (ipolyScale 1 poly_den_h1_pos) = true := by decide
theorem alg_id_D : ipolyEq (ipolyScale 1 alg_D) (ipolyScale 1 poly_D_pos) = true := by decide
theorem alg_id_Mc1 : ipolyEq (ipolyScale 100 (ipolyScale 2 (ipolyMul alg_den_h1 alg_D))) (ipolyScale 1 poly_M_c1_pos) = true := by decide
theorem alg_id_c1_ratio : ipolyEq (ipolyMul poly_N_c1 (ipolyScale (2 * h0Den * h0Den) (ipolyMul alg_den_h1 alg_D))) (ipolyMul poly_M_c1_pos (ipolyMul alg_facC alg_facB)) = true := by decide
theorem alg_id_branch1 : ipolyEq (ipolyScale 1 (ipolySub poly_N_c1 (ipolyScale 2 poly_M_c1_pos))) (ipolyScale 1 poly_branch1_margin) = true := by decide

-- Scaled genus-0 curve ((q - 1)*h1^2 - 2*q*h1 + 2) * h1Den^2:
def alg_curve : List Int :=
  let h1sq := ipolyMul h1Poly h1Poly
  let t1 := ipolyMul (ipolySub pQ pOne) h1sq
  let t2 := ipolyScale (2 * h1Den) (ipolyMul pQ h1Poly)
  let t3 := [2 * h1Den * h1Den]
  ipolyAdd (ipolySub t1 t2) t3

-- Scaled (1 - q*h0) * h0Den = (1 + s^2*h0) * h0Den:
def alg_1mqh0 : List Int :=
  ipolyAdd [h0Den] (ipolyMul pS2 h0Poly)

-- Scaled (h1 + q*h0 - q*h0*h1) * h0Den * h1Den:
def alg_lam21_fac : List Int :=
  let t1 := ipolyScale h0Den h1Poly
  let t2 := ipolyScale h1Den (ipolyMul pQ h0Poly)
  let t3 := ipolyMul pQ (ipolyMul h0Poly h1Poly)
  ipolySub (ipolyAdd t1 t2) t3

-- Exact symbolic kernel reconstruction of ALL remaining 6 polynomials directly from (h0Poly, h1Poly):
def alg_S11 : List Int :=
  ipolyMul (ipolyMul p1pS2 h1Poly) (ipolyMul alg_curve alg_facC)

def alg_lam01 : List Int :=
  ipolyMul (ipolyMul h1Poly p1pS2) alg_1mqh0

def alg_lam02 : List Int :=
  ipolyScale h1Den alg_1mqh0

def alg_lam20 : List Int :=
  ipolySub (ipolyAdd alg_lam01 alg_lam02) alg_D

def alg_lam21 : List Int :=
  ipolyMul (ipolyMul h1Poly p1pS2) alg_lam21_fac

def alg_lam12 : List Int :=
  ipolyAdd (ipolyMul alg_den_h1 alg_lam01) (ipolyScale 1 alg_lam21)

theorem alg_id_S11 : ipolyEq alg_S11 poly_S11_num = true := by decide
theorem alg_id_lam01 : ipolyEq alg_lam01 poly_lam01_num = true := by decide
theorem alg_id_lam02 : ipolyEq alg_lam02 poly_lam02_num = true := by decide
theorem alg_id_lam20 : ipolyEq alg_lam20 poly_lam20_num = true := by decide
theorem alg_id_lam21 : ipolyEq alg_lam21 poly_lam21_num = true := by decide
theorem alg_id_lam12 : ipolyEq alg_lam12 poly_lam12_num = true := by decide

-- Scaled period2PNum(-s^2, h0(s), h1(s)) * h0Den^3 * h1Den:
def alg_p_num : List Int :=
  let q2 := ipolyMul pQ pQ
  let h02 := ipolyMul h0Poly h0Poly
  let h03 := ipolyMul h02 h0Poly
  let t1 := ipolyMul (ipolyMul h03 h1Poly) q2
  let t2 := ipolyScale h1Den (ipolyMul h03 pQ)
  let t3 := ipolyScale (2 * h0Den) (ipolyMul (ipolyMul h02 h1Poly) q2)
  let t4 := ipolyScale h0Den (ipolyMul (ipolyMul h02 h1Poly) pQ)
  let t5 := ipolyScale (2 * h0Den * h1Den) (ipolyMul h02 pQ)
  let t6 := ipolyScale (2 * h0Den * h1Den) h02
  let t7 := ipolyScale (3 * h0Den * h0Den) (ipolyMul (ipolyMul h0Poly h1Poly) pQ)
  let t8 := ipolyScale (3 * h0Den * h0Den * h1Den) h0Poly
  let t9 := ipolyScale (h0Den * h0Den * h0Den) h1Poly
  ipolySub (ipolySub (ipolyAdd (ipolyAdd (ipolyAdd (ipolySub (ipolySub (ipolySub t1 t2) t3) t4) t5) t6) t7) t8) t9

def poly_p_num : List Int := [194448000, -1289808000, 3396854600, -6869318400, 14072744160, -27617268960, 43260159244, -51837643296, 48968657466, -34681288320, 16763144886, -3401771256, -1233264825, 2464020000, -855562500]
def leaves_p_num : List BernLeaf := [
    { A := 0, B := 28, L := 125, S := 8879324287482330322265625000000000000000000000,
      bs := [9483550456934608519077301025390625, 8477053357637487351894378662109375, 7561904266197234392166137695312500, 6727758342164754867553710937500000, 5965996997377464473247528076171875, 5269348472458620121479034423828125, 4631597167405568404411315917968750, 4047360881282403509799255371093750, 3511920157006910769064594970703125, 3021087768611702927140110029296875, 2571109289923224155062268952375000, 2158587872626612690564236691189500, 1780428022437086633864343750302775, 1433794455964349057656066660226985, 1116083203745839081403595862684338] }
  ]
theorem alg_id_p_num : ipolyEq alg_p_num poly_p_num = true := by decide
theorem check_p_num : bernCoverOk poly_p_num 0 1 28 125 leaves_p_num = true := by decide
theorem pos_p_num {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_p_num s := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ s := by
    have h0 : ofInt K 0 / ofInt K 1 = (0 : K) := by
      apply mul_right_cancel (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1)))
      rw [div_mul_cancel _ (ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))), zero_mul, ofInt_zero]
    rw [h0]; exact le_of_lt hs0
  exact bernCover_sound check_p_num hlo hsB

def sosScale : Int := 400
def a0Scaled : List Int := ipolyScale (400) poly_gd_a0
def uScaled : List Int := ipolyScale (80) poly_gd_u_vanishing_ord2
def vScaled : List Int := ipolyScale (80) poly_gd_v

theorem alg_id_sos_t2 :
    ipolyEq
      (ipolyScale (8 * sosScale * t0Den) (ipolyMul (ipolyPow p1mS2 2) poly_M_c1_pos))
      (ipolySub (ipolyScale t0Den a0Scaled)
        (ipolyScale (16 * sosScale) (ipolyMul pS2 (ipolyMul poly_M_c1_pos t0Poly)))) = true := by decide

theorem alg_id_sos_t1 :
    ipolyEq
      (ipolyScale (sosScale * t0Den * t0Den)
        (ipolySub (ipolyScale (-8) (ipolyMul (ipolyPow p1mS2 2) poly_M_c1_pos))
          (ipolyScale 2 (ipolyMul (ipolyPow p1mS2 3) poly_N_c1))))
      (ipolyAdd
        (ipolySub (ipolyScale (8 * sosScale) (ipolyMul pS2 (ipolyMul poly_M_c1_pos (ipolyPow t0Poly 2))))
          (ipolyScale (2 * t0Den) (ipolyMul a0Scaled t0Poly)))
        (ipolyScale (t0Den * t0Den) (ipolySub uScaled vScaled))) = true := by decide

theorem alg_id_sos_t0 :
    ipolyEq
      (ipolyScale (2 * sosScale * t0Den * t0Den) (ipolyMul (ipolyPow p1mS2 3) poly_N_c1))
      (ipolyAdd (ipolyMul a0Scaled (ipolyPow t0Poly 2))
        (ipolyScale (t0Den * t0Den) vScaled)) = true := by decide

/-! ### Master Continuum Theorem I (`∀ q ∈ [-0.050176, 0)`) -/

def h1Eval {K : Type u} [OrderedField K] (s : K) : K :=
  evalIPoly K h1Poly s / ofInt K h1Den

def h0Eval {K : Type u} [OrderedField K] (s : K) : K :=
  evalIPoly K h0Poly s / ofInt K h0Den

def c1Eval {K : Type u} [OrderedField K] (s : K) : K :=
  evalIPoly K poly_N_c1 s / evalIPoly K poly_M_c1_pos s

/-- **Continuum Theorem I**: For EVERY `s ∈ (0, 28/125]` (i.e. EVERY `q = -s^2 ∈ [-0.050176, 0)`),
    all 13 exact univariate certificate polynomials are strictly positive (so the Period-2
    Cyclic GD Lyapunov certificate is strictly PSD with all 5 multipliers positive), AND the
    certified slope `c1Eval s` strictly beats `gdOptSlope (-s^2) h` for EVERY admissible
    constant-stepsize GD `h ∈ (0, 2/(1 - s^2))`! -/
theorem continuum_period2_cyclic_gd_beats_gd {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125) :
    0 < evalIPoly K poly_D_pos s ∧
    0 < evalIPoly K poly_den_h1_pos s ∧
    0 < evalIPoly K poly_M_c1_pos s ∧
    0 < evalIPoly K poly_S11_num s ∧
    0 < evalIPoly K poly_lam01_num s ∧
    0 < evalIPoly K poly_lam02_num s ∧
    0 < evalIPoly K poly_lam12_num s ∧
    0 < evalIPoly K poly_lam20_num s ∧
    0 < evalIPoly K poly_lam21_num s ∧
    (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1Eval s) := by
  have hD := pos_D_pos hs0 hsB
  have hden := pos_den_h1_pos hs0 hsB
  have hM := pos_M_c1_pos hs0 hsB
  have hS11 := pos_S11_num hs0 hsB
  have hl01 := pos_lam01_num hs0 hsB
  have hl02 := pos_lam02_num hs0 hsB
  have hl12 := pos_lam12_num hs0 hsB
  have hl20 := pos_lam20_num hs0 hsB
  have hl21 := pos_lam21_num hs0 hsB
  have hb1p := pos_branch1_margin hs0 hsB
  have ha0p := pos_gd_a0 hs0 hsB
  have hup := pos_gd_u_vanishing_ord2 hs0 hsB
  have hvp := pos_gd_v hs0 hsB
  refine ⟨hD, hden, hM, hS11, hl01, hl02, hl12, hl20, hl21, ?_⟩
  -- First show s < 1 (since s ≤ 28/125 < 1):
  have hs1 : s < 1 := by
    have hB1 : ofInt K 28 / ofInt K 125 < 1 := by
      have h1 : (1 : K) = ofInt K 1 / ofInt K 1 := by
        have hne := ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))
        apply mul_right_cancel hne; rw [div_mul_cancel _ hne, ofInt_one, OrderedField.one_mul]
      rw [h1, div_lt_div_iff (ofInt_pos (by decide)) (ofInt_pos (by decide))]
      rw [← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
    exact lt_of_le_of_lt hsB hB1
  -- Branch 1 margin: 2 - (-s^2) < (1 - (-s^2)) * c1Eval s
  -- Since c1Eval s = N/M > 2 (from N - 2M > 0), (1 + s^2)*c1 > 2*(1 + s^2) > 2 + s^2!
  have hc1_gt2 : twoK K < c1Eval s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_branch1 s
    rw [evalIPoly_scale, evalIPoly_sub, evalIPoly_scale, evalIPoly_scale] at hid
    have hpos_r : 0 < ofInt K 1 * evalIPoly K poly_branch1_margin s :=
      OrderedField.mul_pos (ofInt_pos (by decide)) hb1p
    rw [← hid] at hpos_r
    have hsub_pos := pos_of_mul_pos_left (ofInt_pos (K := K) (by decide : (0 : Int) < 1)) hpos_r
    have h2eq : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    rw [h2eq] at hsub_pos
    have hlt := sub_pos.mp hsub_pos
    unfold c1Eval
    have hdiv : twoK K * evalIPoly K poly_M_c1_pos s / evalIPoly K poly_M_c1_pos s <
        evalIPoly K poly_N_c1 s / evalIPoly K poly_M_c1_pos s := by
      rw [div_lt_div_iff hM hM]; exact mul_lt_mul_of_pos_right hlt hM
    have hsimp : twoK K * evalIPoly K poly_M_c1_pos s / evalIPoly K poly_M_c1_pos s = twoK K := by
      apply mul_right_cancel (ne_of_gt hM); rw [div_mul_cancel _ (ne_of_gt hM)]
    rw [hsimp] at hdiv; exact hdiv
  have hb1 : twoK K - (-(s * s)) < (1 - (-(s * s))) * c1Eval s := by
    have hs2_pos : 0 < s * s := OrderedField.mul_pos hs0 hs0
    have h1ps2 : 0 < 1 + s * s := add_pos OrderedField.zero_lt_one hs2_pos
    have hrew1 : twoK K - (-(s * s)) = twoK K + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    have hrew2 : 1 - (-(s * s)) = 1 + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    rw [hrew1, hrew2]
    have hm := mul_lt_mul_of_pos_left hc1_gt2 h1ps2
    have hstep : twoK K + s * s < (1 + s * s) * twoK K := by
      rw [right_distrib, OrderedField.one_mul]
      have hs2_lt : s * s < (s * s) * twoK K := by
        unfold twoK; rw [OrderedField.left_distrib, mul_one]
        have h := add_lt_add_left hs2_pos (s * s); rw [add_zero] at h; exact h
      exact add_lt_add_left hs2_lt (twoK K)
    exact lt_trans hstep hm
  -- Branch 2 via gd_all_h_dom_t:
  let M := evalIPoly K poly_M_c1_pos s
  let N := evalIPoly K poly_N_c1 s
  let t0 := evalIPoly K t0Poly s / ofInt K t0Den
  let a0 := evalIPoly K a0Scaled s / (ofInt K sosScale * M)
  let u := evalIPoly K uScaled s / (ofInt K sosScale * M)
  let v := evalIPoly K vScaled s / (ofInt K sosScale * M)
  have hSpos : (0 : K) < ofInt K sosScale := ofInt_pos (by decide)
  have hSMpos : 0 < ofInt K sosScale * M := OrderedField.mul_pos hSpos hM
  have ha0_pos : 0 < a0 := div_pos (by unfold a0Scaled; rw [evalIPoly_scale]; exact OrderedField.mul_pos (ofInt_pos (by decide)) ha0p) hSMpos
  have hu_pos : 0 < u := div_pos (by unfold uScaled; rw [evalIPoly_scale]; exact OrderedField.mul_pos (ofInt_pos (by decide)) hup) hSMpos
  have hv_pos : 0 < v := div_pos (by unfold vScaled; rw [evalIPoly_scale]; exact OrderedField.mul_pos (ofInt_pos (by decide)) hvp) hSMpos
  refine gd_all_h_dom_t (t0 := t0) hs0 hs1 hb1 ha0_pos hu_pos hv_pos ?_
  intro t
  -- Prove Q(t) = (8*s^2*t + a0)*(t - t0)^2 + u*t + v*(1 - t) by multiplying by sosScale * M * t0Den^2 > 0!
  have ht0d : (0 : K) < ofInt K t0Den := ofInt_pos (by decide)
  have hfac_ne : (ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den) ≠ 0 :=
    mul_ne_zero (ne_of_gt hSMpos) (mul_ne_zero (ne_of_gt ht0d) (ne_of_gt ht0d))
  have hid2 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_sos_t2 s
  have hid1 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_sos_t1 s
  have hid0 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_sos_t0 s
  -- Extract exact field identities for coefficients of t^2, t^1, t^0:
  have h1ms2_ev : evalIPoly K p1mS2 s = 1 - s * s := by
    simp only [p1mS2, evalIPoly, mul_zero, add_zero, ofInt_zero, ofInt_one, OrderedField.zero_add]
    have hm1 : ofInt K (-1) = -(1 : K) := by rw [ofInt_neg, ofInt_one]
    rw [hm1, mul_neg, mul_one, mul_neg, OrderedField.sub_eq_add_neg]
  have hs2_ev : evalIPoly K pS2 s = s * s := by
    simp only [pS2, evalIPoly, mul_zero, add_zero, ofInt_zero, ofInt_one, OrderedField.zero_add, mul_one]
  -- Multiply both sides of Q(t) == RHS(t) by SM * t0Den^2 and match powers of t!
  have hc2 : ofNat K 8 * ((1 - s * s) * (1 - s * s)) = a0 - twoK K * (ofNat K 8 * (s * s)) * t0 := by
    apply mul_right_cancel (mul_ne_zero (ne_of_gt hSMpos) (ne_of_gt ht0d))
    simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow, evalIPoly_sub, h1ms2_ev, hs2_ev, kpow, mul_one] at hid2
    have h8 : ofInt K 8 = ofNat K 8 := rfl
    have h16 : ofInt K 16 = twoK K * ofNat K 8 := by
      rw [← ofNat_two_eq_twoK, ← ofNat_mul]; rfl
    dsimp only [a0, t0]
    conv => rhs; rw [right_distrib_sub]
    have ha : (evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * ((ofInt K sosScale * M) * ofInt K t0Den) =
        ofInt K t0Den * evalIPoly K a0Scaled s := by
      rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSMpos), OrderedField.mul_comm]
    have hb : (twoK K * (ofNat K 8 * (s * s)) * (evalIPoly K t0Poly s / ofInt K t0Den)) * ((ofInt K sosScale * M) * ofInt K t0Den) =
        ofInt K (16 * sosScale) * ((s * s) * (M * evalIPoly K t0Poly s)) := by
      rw [ofInt_mul, h16]
      have hr : (twoK K * (ofNat K 8 * (s * s)) * (evalIPoly K t0Poly s / ofInt K t0Den)) * ((ofInt K sosScale * M) * ofInt K t0Den) =
          twoK K * ofNat K 8 * ofInt K sosScale * ((s * s) * (M * ((evalIPoly K t0Poly s / ofInt K t0Den) * ofInt K t0Den))) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt ht0d)]
    have hl : (ofNat K 8 * ((1 - s * s) * (1 - s * s))) * ((ofInt K sosScale * M) * ofInt K t0Den) =
        ofInt K (8 * sosScale * t0Den) * (((1 - s * s) * (1 - s * s)) * M) := by
      rw [ofInt_mul, ofInt_mul, h8]; ac_rfl
    rw [ha, hb, hl]; exact hid2
  have hc1 : -(ofNat K 8 * ((1 - s * s) * (1 - s * s))) -
      twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s =
      ofNat K 8 * (s * s) * (t0 * t0) - twoK K * a0 * t0 + (u - v) := by
    apply mul_right_cancel hfac_ne
    simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow, evalIPoly_sub, evalIPoly_add, h1ms2_ev, hs2_ev, kpow, mul_one] at hid1
    have h8 : ofInt K 8 = ofNat K 8 := rfl
    have hm8 : ofInt K (-8) = -(ofNat K 8) := by rw [ofInt_neg]; rfl
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    dsimp only [c1Eval, a0, t0, u, v]
    conv => lhs; rw [right_distrib_sub]
    conv => rhs; rw [right_distrib, right_distrib_sub]
    have hL1 : (-(ofNat K 8 * ((1 - s * s) * (1 - s * s)))) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (sosScale * t0Den * t0Den) * (ofInt K (-8) * (((1 - s * s) * (1 - s * s)) * M)) := by
      rw [ofInt_mul, ofInt_mul, hm8, neg_mul, neg_mul, mul_neg]; ac_rfl
    have hL2 : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (N / M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (sosScale * t0Den * t0Den) * (ofInt K 2 * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * N)) := by
      rw [ofInt_mul, ofInt_mul, h2]
      have hr : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (N / M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          ofInt K sosScale * ofInt K t0Den * ofInt K t0Den * (twoK K * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * ((N / M) * M))) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hM)]
    have hR1 : (ofNat K 8 * (s * s) * ((evalIPoly K t0Poly s / ofInt K t0Den) * (evalIPoly K t0Poly s / ofInt K t0Den))) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (8 * sosScale) * ((s * s) * (M * (evalIPoly K t0Poly s * evalIPoly K t0Poly s))) := by
      rw [ofInt_mul, h8]
      have hr : (ofNat K 8 * (s * s) * ((evalIPoly K t0Poly s / ofInt K t0Den) * (evalIPoly K t0Poly s / ofInt K t0Den))) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          ofNat K 8 * ofInt K sosScale * ((s * s) * (M * (((evalIPoly K t0Poly s / ofInt K t0Den) * ofInt K t0Den) * ((evalIPoly K t0Poly s / ofInt K t0Den) * ofInt K t0Den)))) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt ht0d)]
    have hR2 : (twoK K * (evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * (evalIPoly K t0Poly s / ofInt K t0Den)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (2 * t0Den) * (evalIPoly K a0Scaled s * evalIPoly K t0Poly s) := by
      rw [ofInt_mul, h2]
      have hr : (twoK K * (evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * (evalIPoly K t0Poly s / ofInt K t0Den)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          twoK K * ofInt K t0Den * (((evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * (ofInt K sosScale * M)) * ((evalIPoly K t0Poly s / ofInt K t0Den) * ofInt K t0Den)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hSMpos), div_mul_cancel _ (ne_of_gt ht0d)]
    have hR3 : (evalIPoly K uScaled s / (ofInt K sosScale * M) - evalIPoly K vScaled s / (ofInt K sosScale * M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (t0Den * t0Den) * (evalIPoly K uScaled s - evalIPoly K vScaled s) := by
      rw [ofInt_mul, right_distrib_sub]
      have ha : (evalIPoly K uScaled s / (ofInt K sosScale * M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          (ofInt K t0Den * ofInt K t0Den) * evalIPoly K uScaled s := by
        rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSMpos), OrderedField.mul_comm]
      have hb : (evalIPoly K vScaled s / (ofInt K sosScale * M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          (ofInt K t0Den * ofInt K t0Den) * evalIPoly K vScaled s := by
        rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSMpos), OrderedField.mul_comm]
      rw [ha, hb, ← left_distrib_sub]
    rw [hL1, hL2, hR1, hR2, hR3, ← left_distrib_sub]
    exact hid1
  have hc0 : twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s = a0 * (t0 * t0) + v := by
    apply mul_right_cancel hfac_ne
    simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow, evalIPoly_add, h1ms2_ev, kpow, mul_one] at hid0
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    dsimp only [c1Eval, a0, t0, v]
    conv => rhs; rw [right_distrib]
    have hL : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (N / M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (2 * sosScale * t0Den * t0Den) * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * N) := by
      rw [ofInt_mul, ofInt_mul, ofInt_mul, h2]
      have hr : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (N / M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          twoK K * ofInt K sosScale * ofInt K t0Den * ofInt K t0Den * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * ((N / M) * M)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hM)]
    have hR1 : ((evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * ((evalIPoly K t0Poly s / ofInt K t0Den) * (evalIPoly K t0Poly s / ofInt K t0Den))) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        evalIPoly K a0Scaled s * (evalIPoly K t0Poly s * evalIPoly K t0Poly s) := by
      have hr : ((evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * ((evalIPoly K t0Poly s / ofInt K t0Den) * (evalIPoly K t0Poly s / ofInt K t0Den))) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
          ((evalIPoly K a0Scaled s / (ofInt K sosScale * M)) * (ofInt K sosScale * M)) * (((evalIPoly K t0Poly s / ofInt K t0Den) * ofInt K t0Den) * ((evalIPoly K t0Poly s / ofInt K t0Den) * ofInt K t0Den)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hSMpos), div_mul_cancel _ (ne_of_gt ht0d)]
    have hR2 : (evalIPoly K vScaled s / (ofInt K sosScale * M)) * ((ofInt K sosScale * M) * (ofInt K t0Den * ofInt K t0Den)) =
        ofInt K (t0Den * t0Den) * evalIPoly K vScaled s := by
      rw [ofInt_mul, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSMpos), OrderedField.mul_comm]
    rw [hL, hR1, hR2]; exact hid0
  -- Assemble Q(t) = c3*t^3 + c2*t^2 + c1*t + c0 directly from hc2, hc1, hc0:
  have hsq : (t - t0) * (t - t0) = t * t - twoK K * t * t0 + t0 * t0 := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul]
    rw [neg_add, neg_neg]
    have h2 : twoK K * t * t0 = t * t0 + t * t0 := by unfold twoK; rw [right_distrib, OrderedField.one_mul, right_distrib]
    have hcm : t0 * t = t * t0 := OrderedField.mul_comm _ _
    rw [h2, hcm, neg_add]; ac_rfl
  have hL_poly :
      ofNat K 8 * (s * s) * (t * (t * t)) +
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * (t * t) -
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * t +
        twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s * (1 - t) =
      ofNat K 8 * (s * s) * (t * (t * t)) +
        (ofNat K 8 * ((1 - s * s) * (1 - s * s))) * (t * t) +
        (-(ofNat K 8 * ((1 - s * s) * (1 - s * s))) - twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s) * t +
        twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_one, mul_neg, neg_mul, neg_add]; ac_rfl
  have hR_poly :
      (ofNat K 8 * (s * s) * t + a0) * ((t - t0) * (t - t0)) + u * t + v * (1 - t) =
      ofNat K 8 * (s * s) * (t * (t * t)) +
        (a0 - twoK K * (ofNat K 8 * (s * s)) * t0) * (t * t) +
        (ofNat K 8 * (s * s) * (t0 * t0) - twoK K * a0 * t0 + (u - v)) * t +
        (a0 * (t0 * t0) + v) := by
    rw [hsq]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_one, mul_neg, neg_mul, neg_add]
    have m1 : ofNat K 8 * (s * s) * t * (t * t) = ofNat K 8 * (s * s) * (t * (t * t)) := by ac_rfl
    have m2 : ofNat K 8 * (s * s) * t * (twoK K * t * t0) = twoK K * (ofNat K 8 * (s * s)) * t0 * (t * t) := by ac_rfl
    have m3 : ofNat K 8 * (s * s) * t * (t0 * t0) = ofNat K 8 * (s * s) * (t0 * t0) * t := by ac_rfl
    have m4 : a0 * (twoK K * t * t0) = twoK K * a0 * t0 * t := by ac_rfl
    rw [m1, m2, m3, m4]; ac_rfl
  rw [hL_poly, hR_poly, hc1, hc2, hc0]

/-- **End-to-End Continuum Theorem I Trajectory Guarantee (`∀ q = -s^2 ∈ [-0.050176, 0)`)**:
    For EVERY `[OrderedField K]`, EVERY `[InnerSpace K E]`, EVERY `s ∈ (0, 28/125]`, and EVERY
    Period-2 Cyclic GD trajectory `(x_k, g_k, f_k)` with steps `(h0Eval s, h1Eval s)` on any
    `(-s^2, 1)`-smooth hypoconvex function satisfying `DescentLB`:
    1. Every dual multiplier (`λ01, λ02, λ12, λ20, λ21`), the PSD slack `S11`, and the Lyapunov
       potential weight `p(s) = period2P (-s^2) (h0Eval s) (h1Eval s)` are strictly positive,
    2. For EVERY integer `M : Nat`, the concrete trajectory stationarity guarantee holds:
       `(1 + 2*p(s) + (2*M)*c1Eval s) * gmin ≤ 2*(f(x_0) - f_star) + 2*p(s)*‖g(x_0)‖²`,
    3. AND `c1Eval s` strictly beats `gdOptSlope (-s^2) h` for EVERY admissible constant GD stepsize! -/
theorem continuum_period2_cyclic_gd_trajectory_with_lb
    {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {s : K} (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M * 2))
    (hstep0 : ∀ m : Nat, m < M → x (m * 2 + 1) = x (m * 2) - InnerSpace.smul (h0Eval s) (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, m < M → x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul (h1Eval s) (g (x (m * 2 + 1))))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M * 2))
    (hgmin : ∀ k : Nat, k ≤ M * 2 → gmin ≤ nsq (g (x k))) :
    let q := -(s * s)
    let p := period2P q (h0Eval s) (h1Eval s)
    (0 < p) ∧
    (1 + twoK K * p + ofNat K (M * 2) * c1Eval s) * gmin ≤
      twoK K * (f (x 0) - f_star) + twoK K * p * nsq (g (x 0)) ∧
    (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < c1Eval s) := by
  intro q p
  have hmain := continuum_period2_cyclic_gd_beats_gd hs0 hsB
  obtain ⟨hDp, hdenp, hMp, hS11p, hl01p, hl02p, hl12p, hl20p, hl21p, hdom⟩ := hmain
  have hpp := pos_p_num hs0 hsB
  -- Positive integer denominators:
  have hd0 : (0 : K) < ofInt K h0Den := ofInt_pos (by decide)
  have hd1 : (0 : K) < ofInt K h1Den := ofInt_pos (by decide)
  have h1mq_pos : 0 < 1 - q := by
    have : 1 - q = 1 + s * s := by simp only [q, OrderedField.sub_eq_add_neg, neg_neg]
    rw [this]; exact add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hs0 hs0)
  -- Helper evalIPoly lemmas for pOne, pS2, pQ, p1mS2, p1pS2:
  have ev_pOne : evalIPoly K pOne s = 1 := by simp [pOne, evalIPoly, mul_zero, add_zero, ofInt_one]
  have ev_pS2 : evalIPoly K pS2 s = s * s := by
    simp [pS2, evalIPoly, mul_zero, add_zero, ofInt_zero, ofInt_one, OrderedField.zero_add, mul_one]
  have ev_pQ : evalIPoly K pQ s = q := by
    simp only [pQ, q, evalIPoly, mul_zero, add_zero, ofInt_zero, OrderedField.zero_add]
    rw [ofInt_neg, ofInt_one, mul_neg, mul_one, mul_neg]
  have ev_p1mS2 : evalIPoly K p1mS2 s = 1 + q := by
    simp only [p1mS2, q, evalIPoly, mul_zero, add_zero, ofInt_zero, ofInt_one, OrderedField.zero_add]
    rw [ofInt_neg, ofInt_one, mul_neg, mul_one, mul_neg]
  have ev_p1pS2 : evalIPoly K p1pS2 s = 1 - q := by
    simp only [p1pS2, q, evalIPoly, mul_zero, add_zero, ofInt_zero, ofInt_one, OrderedField.zero_add, mul_one,
               OrderedField.sub_eq_add_neg, neg_neg]
  have h2K : ofInt K 2 = twoK K := ofNat_two_eq_twoK
  have h3K : ofInt K 3 = ofNat K 3 := rfl
  have h4K : ofInt K 4 = ofNat K 4 := rfl
  -- Bridge alg_den_h1 -> twoK K - (1 + q) * h1Eval s > 0:
  have hden_ev : (twoK K - (1 + q) * h1Eval s) * ofInt K h1Den = evalIPoly K poly_den_h1_pos s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_den_h1 s
    simp only [evalIPoly_scale, ofInt_one, OrderedField.one_mul] at hid
    rw [← hid]; unfold alg_den_h1 h1Eval
    rw [evalIPoly_sub, evalIPoly_mul, ev_p1mS2, right_distrib_sub, OrderedField.mul_assoc,
        div_mul_cancel _ (ne_of_gt hd1)]
    simp only [evalIPoly, mul_zero, add_zero, ofInt_mul, h2K]
  have hden_h1_pos : 0 < twoK K - (1 + q) * h1Eval s :=
    pos_of_mul_pos_left hd1 (by rw [OrderedField.mul_comm, hden_ev]; exact hdenp)
  -- Bridge alg_D -> period2D q (h0Eval s) (h1Eval s) > 0:
  have hD_ev : period2D q (h0Eval s) (h1Eval s) * (ofInt K h0Den * ofInt K h1Den) = evalIPoly K poly_D_pos s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_D s
    simp only [evalIPoly_scale, ofInt_one, OrderedField.one_mul] at hid
    rw [← hid]; unfold alg_D period2D h0Eval h1Eval
    simp only [evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale, ev_pQ, ev_pOne, ev_p1mS2, ev_p1pS2,
               evalIPoly, mul_zero, add_zero, ofInt_mul, h2K]
    rw [right_distrib, right_distrib, right_distrib_sub]
    have t1 : q * (q - 1) * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
        (ofInt K h0Den * ofInt K h1Den) = q * (q - 1) * (evalIPoly K h0Poly s * evalIPoly K h1Poly s) := by
      have ha : q * (q - 1) * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
          (ofInt K h0Den * ofInt K h1Den) =
          q * (q - 1) * (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                         ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
    have t2 : (1 + q) * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h1Den) =
        ofInt K h1Den * ((1 + q) * evalIPoly K h0Poly s) := by
      have ha : (1 + q) * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h1Den) =
          ofInt K h1Den * ((1 + q) * ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
    have t3 : (1 - q) * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den) =
        ofInt K h0Den * ((1 - q) * evalIPoly K h1Poly s) := by
      have ha : (1 - q) * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den) =
          ofInt K h0Den * ((1 - q) * ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
    have t4 : twoK K * (ofInt K h0Den * ofInt K h1Den) = twoK K * ofInt K h0Den * ofInt K h1Den := by ac_rfl
    rw [t1, t2, t3, t4]
  have hD_pos : 0 < period2D q (h0Eval s) (h1Eval s) :=
    pos_of_mul_pos_left (OrderedField.mul_pos hd0 hd1) (by rw [OrderedField.mul_comm, hD_ev]; exact hDp)
  -- Helper: denH1 = (1 + q) * h1 - 2 = -(2 - (1 + q) * h1) < 0:
  let denH1 : K := (1 + q) * h1Eval s - twoK K
  have hdenH1_eq : denH1 = -(twoK K - (1 + q) * h1Eval s) := by
    simp only [denH1, OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
  have hneg_of_pos : ∀ (a : K), 0 < a → -a < 0 := by
    intro a ha; apply sub_pos.mp; rw [zero_sub, neg_neg]; exact ha
  have hpos_of_neg : ∀ (a : K), a < 0 → 0 < -a := by
    intro a ha; have h := sub_pos.mpr ha; rw [zero_sub] at h; exact h
  have hdenH1_neg : denH1 < 0 := by
    rw [hdenH1_eq]; exact hneg_of_pos _ hden_h1_pos
  have hpos_div_neg : ∀ (a b : K), a < 0 → b < 0 → 0 < a / b := by
    intro a b ha hb
    have hna := hpos_of_neg a ha
    have hnb := hpos_of_neg b hb
    have heq : a / b = (-a) / (-b) := by
      rw [div_eq_div_iff (ne_of_lt hb) (ne_of_gt hnb), mul_neg, neg_mul]
    rw [heq]; exact div_pos hna hnb
  have hdenD_neg : denH1 * period2D q (h0Eval s) (h1Eval s) < 0 := by
    have h := OrderedField.mul_pos (hpos_of_neg _ hdenH1_neg) hD_pos
    rw [neg_mul] at h; exact hneg_of_pos _ h |> fun hh => by rw [neg_neg] at hh; exact hh
  -- Helper: evalPoly3 q h0 h1 pL_ij positivity via alg_id_lam01..21!
  have h1mqh0_ev : (1 - q * h0Eval s) * ofInt K h0Den = evalIPoly K alg_1mqh0 s := by
    unfold alg_1mqh0 h0Eval
    simp only [evalIPoly_add, evalIPoly_mul, ev_pS2, evalIPoly, mul_zero, add_zero]
    rw [right_distrib_sub, OrderedField.one_mul, OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hd0)]
    simp only [q, OrderedField.sub_eq_add_neg, neg_mul, neg_neg]
  have hfacC_ev : (q * q * h0Eval s * h1Eval s - q * h0Eval s - q * h1Eval s + twoK K) *
      (ofInt K h0Den * ofInt K h1Den) = evalIPoly K alg_facC s := by
    unfold alg_facC h0Eval h1Eval
    simp only [evalIPoly_add, evalIPoly_mul, evalIPoly_scale, ev_pS2, evalIPoly, mul_zero, add_zero, ofInt_mul, h2K]
    rw [right_distrib, right_distrib_sub, right_distrib_sub]
    have t1 : q * q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
        (ofInt K h0Den * ofInt K h1Den) = (s * s * (s * s)) * (evalIPoly K h0Poly s * evalIPoly K h1Poly s) := by
      have hqq : q * q = s * s * (s * s) := by simp only [q, neg_mul, mul_neg, neg_neg]
      have ha : q * q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
          (ofInt K h0Den * ofInt K h1Den) =
          (q * q) * (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                     ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1), hqq]
    have t2 : -(q * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h1Den)) =
        ofInt K h1Den * (s * s * evalIPoly K h0Poly s) := by
      have ha : q * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h1Den) =
          ofInt K h1Den * (q * ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0)]; simp only [q, neg_mul, mul_neg, neg_neg]
    have t3 : -(q * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den)) =
        ofInt K h0Den * (s * s * evalIPoly K h1Poly s) := by
      have ha : q * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den) =
          ofInt K h0Den * (q * ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd1)]; simp only [q, neg_mul, mul_neg, neg_neg]
    have t4 : twoK K * (ofInt K h0Den * ofInt K h1Den) = twoK K * ofInt K h0Den * ofInt K h1Den := by ac_rfl
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, t1, t2, t3, t4]
  have hfacB_ev : ((1 + q) * (h0Eval s * h0Eval s) * h1Eval s - twoK K * (h0Eval s * h0Eval s) -
      twoK K * (1 + q) * h0Eval s * h1Eval s + ofNat K 4 * h0Eval s + twoK K * h1Eval s) *
      (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) = evalIPoly K alg_facB s := by
    unfold alg_facB h0Eval h1Eval
    simp only [evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale, ev_p1mS2, ofInt_mul, h2K, h4K]
    rw [right_distrib, right_distrib, right_distrib_sub, right_distrib_sub]
    have t1 : (1 + q) * (evalIPoly K h0Poly s / ofInt K h0Den * (evalIPoly K h0Poly s / ofInt K h0Den)) *
        (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
        (1 + q) * (evalIPoly K h0Poly s * evalIPoly K h0Poly s * evalIPoly K h1Poly s) := by
      have ha : (1 + q) * (evalIPoly K h0Poly s / ofInt K h0Den * (evalIPoly K h0Poly s / ofInt K h0Den)) *
          (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          (1 + q) * (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                     ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                     ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
    have t2 : twoK K * (evalIPoly K h0Poly s / ofInt K h0Den * (evalIPoly K h0Poly s / ofInt K h0Den)) *
        (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
        twoK K * ofInt K h1Den * (evalIPoly K h0Poly s * evalIPoly K h0Poly s) := by
      have ha : twoK K * (evalIPoly K h0Poly s / ofInt K h0Den * (evalIPoly K h0Poly s / ofInt K h0Den)) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          twoK K * ofInt K h1Den * (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                                    ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
    have t3 : twoK K * (1 + q) * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
        (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
        twoK K * ofInt K h0Den * ((1 + q) * (evalIPoly K h0Poly s * evalIPoly K h1Poly s)) := by
      have ha : twoK K * (1 + q) * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          twoK K * ofInt K h0Den * ((1 + q) * (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                                               ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
    have t4 : ofNat K 4 * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
        ofNat K 4 * ofInt K h0Den * ofInt K h1Den * evalIPoly K h0Poly s := by
      have ha : ofNat K 4 * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          ofNat K 4 * ofInt K h0Den * ofInt K h1Den * ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
    have t5 : twoK K * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
        twoK K * ofInt K h0Den * ofInt K h0Den * evalIPoly K h1Poly s := by
      have ha : twoK K * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          twoK K * ofInt K h0Den * ofInt K h0Den * ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
    rw [t1, t2, t3, t4, t5]
  -- Exact identity c1Eval s = period2C1 q (h0Eval s) (h1Eval s):
  have hc1_eq : period2C1 q (h0Eval s) (h1Eval s) = c1Eval s := by
    unfold period2C1 c1Eval
    have hden_ne1 : twoK K * denH1 * period2D q (h0Eval s) (h1Eval s) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt twoK_pos) (ne_of_lt hdenH1_neg)) (ne_of_gt hD_pos)
    rw [div_eq_div_iff hden_ne1 (ne_of_gt hMp)]
    have hsc_pos : (0 : K) < ofInt K h0Den * ofInt K h0Den * ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den) :=
      OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hd0 hd0) hd1) (OrderedField.mul_pos hd0 hd1)
    apply mul_right_cancel (ne_of_gt hsc_pos)
    have hL : -((q * q * h0Eval s * h1Eval s - q * h0Eval s - q * h1Eval s + twoK K) *
        ((1 + q) * (h0Eval s * h0Eval s) * h1Eval s - twoK K * (h0Eval s * h0Eval s) -
          twoK K * (1 + q) * h0Eval s * h1Eval s + ofNat K 4 * h0Eval s + twoK K * h1Eval s)) *
        evalIPoly K poly_M_c1_pos s * (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
        -(evalIPoly K poly_M_c1_pos s * (evalIPoly K alg_facC s * evalIPoly K alg_facB s)) := by
      rw [← hfacC_ev, ← hfacB_ev, neg_mul, neg_mul]; ac_rfl
    have hR : evalIPoly K poly_N_c1 s * (twoK K * denH1 * period2D q (h0Eval s) (h1Eval s)) *
        (ofInt K h0Den * ofInt K h0Den * ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
        -(evalIPoly K poly_N_c1 s * (ofInt K (2 * h0Den * h0Den) * (evalIPoly K alg_den_h1 s * evalIPoly K alg_D s))) := by
      have hd_ev : evalIPoly K alg_den_h1 s = evalIPoly K poly_den_h1_pos s := by
        have h := evalIPoly_eq_of_ipolyEq (K := K) alg_id_den_h1 s
        simp only [evalIPoly_scale, ofInt_one, OrderedField.one_mul] at h; exact h
      have hD_ev' : evalIPoly K alg_D s = evalIPoly K poly_D_pos s := by
        have h := evalIPoly_eq_of_ipolyEq (K := K) alg_id_D s
        simp only [evalIPoly_scale, ofInt_one, OrderedField.one_mul] at h; exact h
      rw [hd_ev, hD_ev', ← hden_ev, ← hD_ev, hdenH1_eq, ofInt_mul, ofInt_mul, h2K, mul_neg, neg_mul, mul_neg, neg_mul]; ac_rfl
    rw [hL, hR]
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_c1_ratio s
    simp only [evalIPoly_mul, evalIPoly_scale] at hid
    rw [hid]
  -- Positivity of S11, all 5 multipliers, p, and c1:
  have hS11_pos : 0 < period2S11 q (h0Eval s) (h1Eval s) := by
    unfold period2S11
    have hnum_ev : (1 - q) * (h1Eval s * ((q - 1) * (h1Eval s * h1Eval s) - twoK K * q * h1Eval s + twoK K) *
        (q * q * h0Eval s * h1Eval s - q * h0Eval s - q * h1Eval s + twoK K)) *
        (ofInt K h1Den * (ofInt K h1Den * ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den)) =
        evalIPoly K poly_S11_num s := by
      have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_S11 s
      rw [← hid]; unfold alg_S11 alg_curve
      simp only [evalIPoly_mul, evalIPoly_add, evalIPoly_sub, evalIPoly_scale, ev_p1pS2, ev_pQ, ev_pOne,
                 evalIPoly, mul_zero, add_zero, ofInt_mul, h2K]
      rw [← hfacC_ev]; unfold h1Eval
      have hcurv : ((q - 1) * (evalIPoly K h1Poly s / ofInt K h1Den * (evalIPoly K h1Poly s / ofInt K h1Den)) -
          twoK K * q * (evalIPoly K h1Poly s / ofInt K h1Den) + twoK K) * (ofInt K h1Den * ofInt K h1Den) =
          (q - 1) * (evalIPoly K h1Poly s * evalIPoly K h1Poly s) -
          twoK K * ofInt K h1Den * (q * evalIPoly K h1Poly s) + twoK K * ofInt K h1Den * ofInt K h1Den := by
        rw [right_distrib, right_distrib_sub]
        have t1 : (q - 1) * (evalIPoly K h1Poly s / ofInt K h1Den * (evalIPoly K h1Poly s / ofInt K h1Den)) *
            (ofInt K h1Den * ofInt K h1Den) = (q - 1) * (evalIPoly K h1Poly s * evalIPoly K h1Poly s) := by
          have ha : (q - 1) * (evalIPoly K h1Poly s / ofInt K h1Den * (evalIPoly K h1Poly s / ofInt K h1Den)) *
              (ofInt K h1Den * ofInt K h1Den) =
              (q - 1) * (((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) *
                         ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
          rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
        have t2 : twoK K * q * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h1Den * ofInt K h1Den) =
            twoK K * ofInt K h1Den * (q * evalIPoly K h1Poly s) := by
          have ha : twoK K * q * (evalIPoly K h1Poly s / ofInt K h1Den) * (ofInt K h1Den * ofInt K h1Den) =
              twoK K * ofInt K h1Den * (q * ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
          rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
        have t3 : twoK K * (ofInt K h1Den * ofInt K h1Den) = twoK K * ofInt K h1Den * ofInt K h1Den := by ac_rfl
        rw [t1, t2, t3]
      have ha : (1 - q) * (evalIPoly K h1Poly s / ofInt K h1Den *
          ((q - 1) * (evalIPoly K h1Poly s / ofInt K h1Den * (evalIPoly K h1Poly s / ofInt K h1Den)) -
            twoK K * q * (evalIPoly K h1Poly s / ofInt K h1Den) + twoK K) *
          (q * q * h0Eval s * (evalIPoly K h1Poly s / ofInt K h1Den) - q * h0Eval s -
            q * (evalIPoly K h1Poly s / ofInt K h1Den) + twoK K)) *
          (ofInt K h1Den * (ofInt K h1Den * ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den)) =
          ((1 - q) * ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) *
          (((q - 1) * (evalIPoly K h1Poly s / ofInt K h1Den * (evalIPoly K h1Poly s / ofInt K h1Den)) -
            twoK K * q * (evalIPoly K h1Poly s / ofInt K h1Den) + twoK K) * (ofInt K h1Den * ofInt K h1Den)) *
          ((q * q * h0Eval s * (evalIPoly K h1Poly s / ofInt K h1Den) - q * h0Eval s -
            q * (evalIPoly K h1Poly s / ofInt K h1Den) + twoK K) * (ofInt K h0Den * ofInt K h1Den)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hd1), hcurv]; ac_rfl
    have hsc_pos : (0 : K) < ofInt K h1Den * (ofInt K h1Den * ofInt K h1Den) * (ofInt K h0Den * ofInt K h1Den) :=
      OrderedField.mul_pos (OrderedField.mul_pos hd1 (OrderedField.mul_pos hd1 hd1)) (OrderedField.mul_pos hd0 hd1)
    have hprod_pos : 0 < h1Eval s * ((q - 1) * (h1Eval s * h1Eval s) - twoK K * q * h1Eval s + twoK K) *
        (q * q * h0Eval s * h1Eval s - q * h0Eval s - q * h1Eval s + twoK K) :=
      pos_of_mul_pos_left h1mq_pos (pos_of_mul_pos_left hsc_pos (by rw [OrderedField.mul_comm, hnum_ev]; exact hS11p))
    have hnum_neg : -(h1Eval s * ((q - 1) * (h1Eval s * h1Eval s) - twoK K * q * h1Eval s + twoK K) *
        (q * q * h0Eval s * h1Eval s - q * h0Eval s - q * h1Eval s + twoK K)) < 0 :=
      sub_pos.mp (by rw [zero_sub, neg_neg]; exact hprod_pos)
    have hden_neg : twoK K * denH1 * period2D q (h0Eval s) (h1Eval s) < 0 := by
      have ha : twoK K * denH1 * period2D q (h0Eval s) (h1Eval s) = twoK K * (denH1 * period2D q (h0Eval s) (h1Eval s)) := by ac_rfl
      rw [ha]
      have hp := OrderedField.mul_pos twoK_pos (hpos_of_neg _ hdenD_neg)
      rw [mul_neg] at hp; have hn := hneg_of_pos _ hp; rw [neg_neg] at hn; exact hn
    exact hpos_div_neg _ _ hnum_neg hden_neg
  -- Positivity of all 5 multipliers from alg_id_lam01..21:
  have hL01_ev : evalPoly3 q (h0Eval s) (h1Eval s) pL01 * (ofInt K h0Den * ofInt K h1Den) =
      denH1 * evalIPoly K poly_lam01_num s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam01 s
    rw [← hid]; unfold alg_lam01 pL01 pDenH1 pOnePlusQ
    simp only [evalPoly3_mul, evalPoly3_sub, evalPoly3_add, evalPoly3_p1, evalPoly3_p2, evalPoly3_Q,
               evalPoly3_H0, evalPoly3_H1, evalIPoly_mul, ev_p1pS2]
    have hflip : (q - 1) * (q * h0Eval s - 1) = (1 - q) * (1 - q * h0Eval s) := by
      have h1 : q - 1 = -(1 - q) := by simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      have h2 : q * h0Eval s - 1 = -(1 - q * h0Eval s) := by simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      rw [h1, h2, neg_mul, mul_neg, neg_neg]
    rw [hflip, ← h1mqh0_ev]; unfold h1Eval
    have ha : ((1 + q) * (evalIPoly K h1Poly s / ofInt K h1Den) - twoK K) *
        (evalIPoly K h1Poly s / ofInt K h1Den * ((1 - q) * (1 - q * h0Eval s))) * (ofInt K h0Den * ofInt K h1Den) =
        denH1 * (((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) * (1 - q) *
          ((1 - q * h0Eval s) * ofInt K h0Den)) := by unfold denH1 h1Eval; ac_rfl
    rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
  have hL02_ev : evalPoly3 q (h0Eval s) (h1Eval s) pL02 * (ofInt K h0Den * ofInt K h1Den) =
      denH1 * evalIPoly K poly_lam02_num s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam02 s
    rw [← hid]; unfold alg_lam02 pL02 pDenH1 pOnePlusQ
    simp only [evalPoly3_mul, evalPoly3_neg, evalPoly3_sub, evalPoly3_add, evalPoly3_p1, evalPoly3_p2, evalPoly3_Q,
               evalPoly3_H0, evalPoly3_H1, evalIPoly_scale]
    have hflip : -(q * h0Eval s - 1) = 1 - q * h0Eval s := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [hflip, ← h1mqh0_ev]
    have ha : ((1 + q) * h1Eval s - twoK K) * (1 - q * h0Eval s) * (ofInt K h0Den * ofInt K h1Den) =
        denH1 * (ofInt K h1Den * ((1 - q * h0Eval s) * ofInt K h0Den)) := by unfold denH1; ac_rfl
    rw [ha]
  have hL20_ev : evalPoly3 q (h0Eval s) (h1Eval s) pL20 * (ofInt K h0Den * ofInt K h1Den) =
      denH1 * evalIPoly K poly_lam20_num s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam20 s
    have h01 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam01 s
    have h02 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam02 s
    have hD' := evalIPoly_eq_of_ipolyEq (K := K) alg_id_D s
    simp only [evalIPoly_scale, ofInt_one, OrderedField.one_mul] at hD'
    unfold pL20
    rw [evalPoly3_sub, evalPoly3_add, evalPoly3_mul, right_distrib_sub, right_distrib, hL01_ev, hL02_ev]
    have hden_ev' : evalPoly3 q (h0Eval s) (h1Eval s) pDenH1 = denH1 := by
      unfold pDenH1 pOnePlusQ denH1
      simp only [evalPoly3_sub, evalPoly3_mul, evalPoly3_add, evalPoly3_p1, evalPoly3_p2, evalPoly3_Q, evalPoly3_H1]
    have hD_ev3 : evalPoly3 q (h0Eval s) (h1Eval s) pD = period2D q (h0Eval s) (h1Eval s) := by
      unfold pD pOnePlusQ pOneMinusQ period2D
      simp only [evalPoly3_add, evalPoly3_sub, evalPoly3_mul, evalPoly3_p1, evalPoly3_p2, evalPoly3_Q,
                 evalPoly3_H0, evalPoly3_H1]; ac_rfl
    rw [hden_ev', hD_ev3, OrderedField.mul_assoc, hD_ev, ← hid]
    unfold alg_lam20; rw [evalIPoly_sub, evalIPoly_add, h01, h02, hD', left_distrib_sub, OrderedField.left_distrib]
  have hL21_ev : evalPoly3 q (h0Eval s) (h1Eval s) pL21 * (ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
      -(evalIPoly K poly_lam21_num s) := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam21 s
    rw [← hid]; unfold alg_lam21 alg_lam21_fac pL21
    simp only [evalPoly3_neg, evalPoly3_mul, evalPoly3_sub, evalPoly3_p1, evalPoly3_Q,
               evalPoly3_H0, evalPoly3_H1, evalIPoly_mul, evalIPoly_sub, evalIPoly_add, evalIPoly_scale, ev_p1pS2, ev_pQ]
    have hflip : (q - 1) * (q * (h0Eval s * h1Eval s) - q * h0Eval s - h1Eval s) =
        (1 - q) * (h1Eval s + q * h0Eval s - q * h0Eval s * h1Eval s) := by
      have h1 : q - 1 = -(1 - q) := by simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      have h2 : q * (h0Eval s * h1Eval s) - q * h0Eval s - h1Eval s =
          -(h1Eval s + q * h0Eval s - q * h0Eval s * h1Eval s) := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.mul_assoc]; ac_rfl
      rw [h1, h2, neg_mul, mul_neg, neg_neg]
    rw [hflip]
    unfold h0Eval h1Eval
    have hfac : (evalIPoly K h1Poly s / ofInt K h1Den + q * (evalIPoly K h0Poly s / ofInt K h0Den) -
        q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den)) *
        (ofInt K h0Den * ofInt K h1Den) =
        ofInt K h0Den * evalIPoly K h1Poly s + ofInt K h1Den * (q * evalIPoly K h0Poly s) -
        q * (evalIPoly K h0Poly s * evalIPoly K h1Poly s) := by
      rw [right_distrib_sub, right_distrib]
      have t1 : evalIPoly K h1Poly s / ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den) =
          ofInt K h0Den * evalIPoly K h1Poly s := by
        have ha : evalIPoly K h1Poly s / ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den) =
            ofInt K h0Den * ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
      have t2 : q * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h1Den) =
          ofInt K h1Den * (q * evalIPoly K h0Poly s) := by
        have ha : q * (evalIPoly K h0Poly s / ofInt K h0Den) * (ofInt K h0Den * ofInt K h1Den) =
            ofInt K h1Den * (q * ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
      have t3 : q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
          (ofInt K h0Den * ofInt K h1Den) = q * (evalIPoly K h0Poly s * evalIPoly K h1Poly s) := by
        have ha : q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) *
            (ofInt K h0Den * ofInt K h1Den) =
            q * (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                 ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den)) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
      rw [t1, t2, t3]
    rw [neg_mul]
    have ha : evalIPoly K h1Poly s / ofInt K h1Den * ((1 - q) *
        (evalIPoly K h1Poly s / ofInt K h1Den + q * (evalIPoly K h0Poly s / ofInt K h0Den) -
          q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den))) *
        (ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
        (((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) * (1 - q)) *
        ((evalIPoly K h1Poly s / ofInt K h1Den + q * (evalIPoly K h0Poly s / ofInt K h0Den) -
          q * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den)) *
          (ofInt K h0Den * ofInt K h1Den)) := by ac_rfl
    rw [ha, div_mul_cancel _ (ne_of_gt hd1), hfac]
  have hL12_ev : evalPoly3 q (h0Eval s) (h1Eval s) pL12 * (ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
      -(evalIPoly K poly_lam12_num s) := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam12 s
    have hdh := evalIPoly_eq_of_ipolyEq (K := K) alg_id_den_h1 s
    have h01 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam01 s
    have h21 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_lam21 s
    simp only [evalIPoly_scale, ofInt_one, OrderedField.one_mul] at hdh
    unfold pL12
    rw [evalPoly3_add, right_distrib, hL21_ev]
    have h1 : evalPoly3 q (h0Eval s) (h1Eval s) pL01 * (ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
        -(evalIPoly K poly_den_h1_pos s * evalIPoly K poly_lam01_num s) := by
      have ha : evalPoly3 q (h0Eval s) (h1Eval s) pL01 * (ofInt K h1Den * (ofInt K h0Den * ofInt K h1Den)) =
          ofInt K h1Den * (evalPoly3 q (h0Eval s) (h1Eval s) pL01 * (ofInt K h0Den * ofInt K h1Den)) := by ac_rfl
      rw [ha, hL01_ev, ← OrderedField.mul_assoc, OrderedField.mul_comm (ofInt K h1Den) denH1, hdenH1_eq, neg_mul, hden_ev, neg_mul]
    rw [h1, ← hid]
    unfold alg_lam12; simp only [evalIPoly_add, evalIPoly_mul, evalIPoly_scale, ofInt_one, OrderedField.one_mul, hdh, h01, h21, neg_add]
  have hneg_of_mul_pos : ∀ (a c : K), 0 < c → a * c < 0 → a < 0 := by
    intro a c hc hac
    have hp : 0 < -a := pos_of_mul_pos_left hc (by rw [OrderedField.mul_comm, neg_mul]; exact hpos_of_neg _ hac)
    have hn := hneg_of_pos _ hp; rw [neg_neg] at hn; exact hn
  have hneg_prod : ∀ (a b : K), a < 0 → 0 < b → a * b < 0 := by
    intro a b ha hb
    have hp := OrderedField.mul_pos (hpos_of_neg _ ha) hb
    rw [neg_mul] at hp; have hn := hneg_of_pos _ hp; rw [neg_neg] at hn; exact hn
  have hl01_nn : 0 ≤ period2Lam01 q (h0Eval s) (h1Eval s) := le_of_lt <|
    hpos_div_neg _ _ (hneg_of_mul_pos _ _ (OrderedField.mul_pos hd0 hd1) (by rw [hL01_ev]; exact hneg_prod _ _ hdenH1_neg hl01p)) hdenD_neg
  have hl02_nn : 0 ≤ period2Lam02 q (h0Eval s) (h1Eval s) := le_of_lt <|
    hpos_div_neg _ _ (hneg_of_mul_pos _ _ (OrderedField.mul_pos hd0 hd1) (by rw [hL02_ev]; exact hneg_prod _ _ hdenH1_neg hl02p)) hdenD_neg
  have hl20_nn : 0 ≤ period2Lam20 q (h0Eval s) (h1Eval s) := le_of_lt <|
    hpos_div_neg _ _ (hneg_of_mul_pos _ _ (OrderedField.mul_pos hd0 hd1) (by rw [hL20_ev]; exact hneg_prod _ _ hdenH1_neg hl20p)) hdenD_neg
  have hl21_nn : 0 ≤ period2Lam21 q (h0Eval s) (h1Eval s) := le_of_lt <|
    hpos_div_neg _ _ (hneg_of_mul_pos _ _ (OrderedField.mul_pos hd1 (OrderedField.mul_pos hd0 hd1))
      (by rw [hL21_ev]; exact sub_pos.mp (by rw [zero_sub, neg_neg]; exact hl21p))) hdenD_neg
  have hl12_nn : 0 ≤ period2Lam12 q (h0Eval s) (h1Eval s) := le_of_lt <|
    hpos_div_neg _ _ (hneg_of_mul_pos _ _ (OrderedField.mul_pos hd1 (OrderedField.mul_pos hd0 hd1))
      (by rw [hL12_ev]; exact sub_pos.mp (by rw [zero_sub, neg_neg]; exact hl12p))) hdenD_neg
  -- Positivity of p = period2P q (h0Eval s) (h1Eval s) via period2P_eq_closed_form + alg_id_p_num + pos_p_num:
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [period2P_eq_closed_form (ne_of_gt h1mq_pos) (ne_of_gt hden_h1_pos) (ne_of_gt hD_pos)]
    have hpnum_ev : period2PNum q (h0Eval s) (h1Eval s) *
        (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) = evalIPoly K poly_p_num s := by
      have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_p_num s
      rw [← hid]; unfold alg_p_num period2PNum h0Eval h1Eval
      simp only [evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale, ev_pQ, ofInt_mul, h2K, h3K]
      rw [right_distrib_sub, right_distrib_sub, right_distrib, right_distrib, right_distrib,
          right_distrib_sub, right_distrib_sub, right_distrib_sub]
      have t1 : (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den) *
          (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) * (q * q) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          evalIPoly K h0Poly s * evalIPoly K h0Poly s * evalIPoly K h0Poly s * evalIPoly K h1Poly s * (q * q) := by
        have ha : (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den) *
            (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den) * (q * q) *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
             ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
             ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) *
            ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) * (q * q) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
      have t2 : (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den) *
          (evalIPoly K h0Poly s / ofInt K h0Den) * q *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          ofInt K h1Den * (evalIPoly K h0Poly s * evalIPoly K h0Poly s * evalIPoly K h0Poly s * q) := by
        have ha : (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den) *
            (evalIPoly K h0Poly s / ofInt K h0Den) * q *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            ofInt K h1Den * ((((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                              ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                              ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) * q) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
      have t3 : twoK K * ((evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den)) *
          (evalIPoly K h1Poly s / ofInt K h1Den) * (q * q) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          twoK K * ofInt K h0Den * (evalIPoly K h0Poly s * evalIPoly K h0Poly s * evalIPoly K h1Poly s * (q * q)) := by
        have ha : twoK K * ((evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den)) *
            (evalIPoly K h1Poly s / ofInt K h1Den) * (q * q) *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            twoK K * ofInt K h0Den * ((((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                                       ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) *
                                      ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) * (q * q)) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
      have t4 : (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den) *
          (evalIPoly K h1Poly s / ofInt K h1Den) * q *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          ofInt K h0Den * (evalIPoly K h0Poly s * evalIPoly K h0Poly s * evalIPoly K h1Poly s * q) := by
        have ha : (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den) *
            (evalIPoly K h1Poly s / ofInt K h1Den) * q *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            ofInt K h0Den * ((((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                              ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) *
                             ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) * q) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
      have t5 : twoK K * ((evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den)) * q *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          twoK K * ofInt K h0Den * ofInt K h1Den * (evalIPoly K h0Poly s * evalIPoly K h0Poly s * q) := by
        have ha : twoK K * ((evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den)) * q *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            twoK K * ofInt K h0Den * ofInt K h1Den *
              ((((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
                ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) * q) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
      have t6 : twoK K * ((evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den)) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          twoK K * ofInt K h0Den * ofInt K h1Den * (evalIPoly K h0Poly s * evalIPoly K h0Poly s) := by
        have ha : twoK K * ((evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h0Poly s / ofInt K h0Den)) *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            twoK K * ofInt K h0Den * ofInt K h1Den *
              (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
               ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den)) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
      have t7 : ofNat K 3 * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den * q) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          ofNat K 3 * ofInt K h0Den * ofInt K h0Den * (evalIPoly K h0Poly s * evalIPoly K h1Poly s * q) := by
        have ha : ofNat K 3 * (evalIPoly K h0Poly s / ofInt K h0Den) * (evalIPoly K h1Poly s / ofInt K h1Den * q) *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            ofNat K 3 * ofInt K h0Den * ofInt K h0Den *
              (((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) *
               ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) * q) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0), div_mul_cancel _ (ne_of_gt hd1)]
      have t8 : ofNat K 3 * (evalIPoly K h0Poly s / ofInt K h0Den) *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          ofNat K 3 * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den * evalIPoly K h0Poly s := by
        have ha : ofNat K 3 * (evalIPoly K h0Poly s / ofInt K h0Den) *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            ofNat K 3 * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den *
              ((evalIPoly K h0Poly s / ofInt K h0Den) * ofInt K h0Den) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd0)]
      have t9 : evalIPoly K h1Poly s / ofInt K h1Den *
          (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
          ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * evalIPoly K h1Poly s := by
        have ha : evalIPoly K h1Poly s / ofInt K h1Den *
            (ofInt K h0Den * ofInt K h0Den * ofInt K h0Den * ofInt K h1Den) =
            ofInt K h0Den * ofInt K h0Den * ofInt K h0Den *
              ((evalIPoly K h1Poly s / ofInt K h1Den) * ofInt K h1Den) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hd1)]
      rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
    have hpnum_pos : 0 < period2PNum q (h0Eval s) (h1Eval s) :=
      pos_of_mul_pos_left (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hd0 hd0) hd0) hd1)
        (by rw [OrderedField.mul_comm, hpnum_ev]; exact hpp)
    exact div_pos hpnum_pos (OrderedField.mul_pos twoK_pos hD_pos)
  -- c1Eval s > 0 directly from N_c1 - 2*M_c1 = poly_branch1_margin > 0:
  have hc1_nn : 0 ≤ period2C1 q (h0Eval s) (h1Eval s) := by
    rw [hc1_eq]; unfold c1Eval
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_branch1 s
    simp only [evalIPoly_scale, evalIPoly_sub, ofInt_one, OrderedField.one_mul, h2K] at hid
    have hN_gt : twoK K * evalIPoly K poly_M_c1_pos s < evalIPoly K poly_N_c1 s := by
      apply sub_pos.mp; rw [hid]; exact pos_branch1_margin hs0 hsB
    have hN_pos : 0 < evalIPoly K poly_N_c1 s :=
      lt_trans (OrderedField.mul_pos twoK_pos hMp) hN_gt
    exact le_of_lt (div_pos hN_pos hMp)
  have htele := period2_trajectory_telescope_with_lb h1mq_pos hden_h1_pos hD_pos
    hl01_nn hl02_nn hl12_nn hl20_nn hl21_nn (le_of_lt hS11_pos) (le_of_lt hp_pos) hc1_nn
    M hlb hstep0 hstep1 hinterp hgmin
  rw [hc1_eq] at htele
  exact ⟨hp_pos, htele, hdom⟩

/-- Explicit `finMin` corollary of Continuum Theorem I directly bounding `min_{0 ≤ k ≤ 2*M} ‖g(x_k)‖²`
    with strictly finite-horizon hypotheses on `0..2*M`. -/
theorem continuum_period2_cyclic_gd_trajectory_finMin
    {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {s : K} (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M * 2))
    (hstep0 : ∀ m : Nat, m < M → x (m * 2 + 1) = x (m * 2) - InnerSpace.smul (h0Eval s) (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, m < M → x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul (h1Eval s) (g (x (m * 2 + 1))))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M * 2)) :
    let q := -(s * s)
    let p := period2P q (h0Eval s) (h1Eval s)
    (0 < p) ∧
    (1 + twoK K * p + ofNat K (M * 2) * c1Eval s) * finMin (fun k => nsq (g (x k))) (M * 2) ≤
      twoK K * (f (x 0) - f_star) + twoK K * p * nsq (g (x 0)) ∧
    (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < c1Eval s) :=
  continuum_period2_cyclic_gd_trajectory_with_lb hs0 hsB M hlb hstep0 hstep1 hinterp
    (finMin_le (fun k => nsq (g (x k))) (M * 2))

end NonconvexCyclicPEP.ContinuumPeriod2GD
