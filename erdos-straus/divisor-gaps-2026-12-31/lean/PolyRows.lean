import ValleySeries
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree

/-! The two exceptional indices reduce to squarefree polynomials away from a
finite set of primes. Each explicit Bézout identity is checked over an
arbitrary commutative ring. -/
open Polynomial Multiple.Valley
namespace PolyRows
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {R : Type*} [CommRing R]

private def run (x a b : R) : ℕ → R × R
  | 0 => (a,b)
  | n+1 =>
    let t := run x a b n
    (t.2,7*(7*x-4)*t.2-(t.1+2*(t.2+(6*x-5))))

private theorem seed {b c y : ℕ} (bm : b%4=3) (ey : 7*b=y+4) (ec : 6*b=c+5) :
    Pair c 7 y 1 b := by
  constructor
  · have e : 1+b+c=y := by omega
    rw [e]; nlinarith only [congrArg (y*·) ey]
  · intro e
    rw [Nat.mul_mod, show y%4=1 by omega] at e
    contradiction

private theorem fromNat {b c y u w : ℕ} (bm : b%4=3) (ey : 7*b=y+4) (ec : 6*b=c+5)
    (up : 0<u) (wp : 0<w) (init : Pair c 7 y u w) (i : ℕ) :
    run (b:R) u w i = (↑(walk c y u w i).1,↑(walk c y u w i).2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have cp : c%8=5 := by omega
    have h := walk_pair cp up wp init i
    obtain ⟨v,z,hv⟩ : ∃ v z, walk c y u w i = (v,z) := ⟨_,_,rfl⟩
    rw [hv] at h ih
    change 0<v ∧ 0<z ∧ Pair c 7 y v z at h
    obtain ⟨d,_,_,sum⟩ := flip (swap h.2.2) cp h.2.1
    have hle : v+2*(z+c)≤7*y*z := by omega
    have hy : 7*(b:R)-4 = y := sub_eq_iff_eq_add.mpr (by simpa using congrArg (Nat.cast : ℕ → R) ey)
    have hc : 6*(b:R)-5 = c := sub_eq_iff_eq_add.mpr (by simpa using congrArg (Nat.cast : ℕ → R) ec)
    rw [run,ih,walk,hv]
    simp only [Nat.cast_sub hle, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hy,hc]

private theorem sep {p : ℕ} [Fact p.Prime] {f a b : (ZMod p)[X]} {n : ℕ}
    (h : a*f + b*derivative f = (n : (ZMod p)[X])) (hn : 0<n) (hp : n<p) :
    Squarefree f := by
  have nz : (n:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hp
  apply Polynomial.Separable.squarefree
  refine ⟨C ((n:ZMod p)⁻¹)*a, C ((n:ZMod p)⁻¹)*b,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,h,← map_natCast (C : ZMod p →+* (ZMod p)[X]),
      ← map_mul,inv_mul_cancel₀ nz,map_one]

private def E (x : R) : List ℤ → R
  | [] => 0
  | a::l => a+x*(E x l)

private def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

private def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (q.map (a*·)) (0::times p q)

private theorem Eplus (x:R) (a b : List ℤ) : E x (plus a b) = E x a + E x b := by
  induction a generalizing b with
  | nil => simp [plus,E]
  | cons v t ih =>
    cases b with
    | nil => simp [plus,E]
    | cons w s =>
      simp only [plus,E,ih,Int.cast_add]
      ring

private theorem Escale (x:R) (v:ℤ) (a : List ℤ) : E x (a.map (v*·)) = v*E x a := by
  induction a with
  | nil => simp [E]
  | cons w s ih =>
    simp only [List.map_cons,E,ih,Int.cast_mul]
    ring

private theorem Etimes (x:R) (a b : List ℤ) : E x (times a b) = E x a * E x b := by
  induction a with
  | nil => simp [times,E]
  | cons v t ih =>
    simp only [times,Eplus,E,ih,Escale,Int.cast_zero]
    ring

private def next (u w : List ℤ) :=
  plus (plus (times [-30,49] w) (u.map ((-1)*·))) [10,-12]

private theorem step {x a b : R} {i : ℕ} {u w d : List ℤ}
    (h : run x a b i = (E x u,E x w)) (eq : next u w = d) :
    run x a b (i+1) = (E x w,E x d) := by
  rw [run,h,←eq]
  simp only [next,Eplus,Etimes,Escale,E,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  congr 1
  ring


def threshold : ℕ := 4673270067912080233343132287355989728688097479067
namespace Backward
private def F (x : R) : R :=
  58622889524776164*x^10
  - 355991152261565912*x^9
  + 972586129149995829*x^8
  - 1574264240091610438*x^7
  + 1671864550575691591*x^6
  - 1217229436189370702*x^5
  + 615298896816167459*x^4
  - 213229839689137138*x^3
  + 48482413974753766*x^2
  - 6531034065271206*x
  + 395819848218604

private def G (x : R) : R :=
  586228895247761640*x^9
  - 3203920370354093208*x^8
  + 7780689033199966632*x^7
  - 11019849680641273066*x^6
  + 10031187303454149546*x^5
  - 6086147180946853510*x^4
  + 2461195587264669836*x^3
  - 639689519067411414*x^2
  + 96964827949507532*x
  - 6531034065271206

private def listF : List ℤ := [395819848218604, -6531034065271206, 48482413974753766, -213229839689137138, 615298896816167459, -1217229436189370702, 1671864550575691591, -1574264240091610438, 972586129149995829, -355991152261565912, 58622889524776164]
private def listG : List ℤ := [-6531034065271206, 96964827949507532, -639689519067411414, 2461195587264669836, -6086147180946853510, 10031187303454149546, -11019849680641273066, 7780689033199966632, -3203920370354093208, 586228895247761640]
private def listA : List ℤ := [-173712744923957273040109649917552492760930281024, 2287020628676457127162728223514481466866544778056, -13169445069024402819212941948626126819446210549452, 43321930717839486656317749105586277824113241389622, -89044930184842677117718047350699809021442267683202, 117103991132779191046031023794193335367442243883110, -96226667130847565654348992380242450997067039133544, 45171289598595036503019522549161474215155975027768, -9274469394540104191245752195685804888346810151640]
private def listB : List ℤ := [-10528034556589404977270328949931792969887769759, 156012500191605000283170919240256192481456421330, -1027241923097004572127754486566134425091896561957, 3944451375659038103505584196276212081475302112790, -9734164571621022425955950513492106830016060000178, 16010439148640086676507676322426644915812449471485, -17550937147057783418879381996472803885324785891812, 12365043743483868045627147876866564587359685260835, -5080326897242233786904131946073666366889582935568, 927446939454010419124575219568580488834681015164]
private def A (x:R) : R := E x listA
private def B (x:R) : R := E x listB
private def w0 : List ℤ := [0, 1]
private def w1 : List ℤ := [1]
private def w2 : List ℤ := [-20, 36]
private def w3 : List ℤ := [609, -2072, 1764]
private def w4 : List ℤ := [-18240, 91953, -154448, 86436]
private def w5 : List ℤ := [546601, -3650290, 9137373, -10161032, 4235364]
private def w6 : List ℤ := [-16379780, 136200184, -452830952, 752475801, -624951488, 207532836]
private def w7 : List ℤ := [490846809, -4884964462, 20249600203, -44752829646, 55615623525, -36848607992, 10169108964]
private def w8 : List ℤ := [-14709024480, 170464227305, -846398433776, 2334062823526, -3860732406916, 3830416259649, -2110655060528, 498286339236]
private def w9 : List ℤ := [440779887601, -5829784054220, 33724450551022, -111450655131158, 230135434936729, -304051527120362, 250999879429677, -118370688142952, 24416030622564]
private def w10 : List ℤ := [-13208687603540, 196321271891732, -1296546536753664, 4993683668111292, -12361284417121696, 20394351709250932, -22426410556727520, 15849616450003497, -6532644637681568, 1196385500505636]
private def w11 : List ℤ := [395819848218609, -6531034065271212, 48482413974753766, -213229839689137138, 615298896816167459, -1217229436189370702, 1671864550575691591, -1574264240091610438, 972586129149995829, -355991152261565912, 58622889524776164]
private theorem bezout (x : R) : A x * F x + B x * G x = 2666826018830576066069855315288858 := by
  have ff : F x = E x listF := by
    simp only [F, E, listF, Int.cast_neg, Int.cast_ofNat]
    ring
  have gg : G x = E x listG := by
    simp only [G, E, listG, Int.cast_neg, Int.cast_ofNat]
    ring
  have eq : plus (times listA listF) (times listB listG) =
      [2666826018830576066069855315288858,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
  unfold A B
  rw [ff,gg,← Etimes,← Etimes,← Eplus,eq]
  simp only [E, Int.cast_zero, Int.cast_ofNat,mul_zero,add_zero]

private theorem calcRun (b : R) :
    F b = (run b b 1 10).2 + (6*b-5) := by
  have h0 : run b b 1 0 = (E b w0,E b w1) := by simp [run,E,w0,w1]
  have h1 := step h0 (show next w0 w1 = w2 by decide +kernel)
  have h2 := step h1 (show next w1 w2 = w3 by decide +kernel)
  have h3 := step h2 (show next w2 w3 = w4 by decide +kernel)
  have h4 := step h3 (show next w3 w4 = w5 by decide +kernel)
  have h5 := step h4 (show next w4 w5 = w6 by decide +kernel)
  have h6 := step h5 (show next w5 w6 = w7 by decide +kernel)
  have h7 := step h6 (show next w6 w7 = w8 by decide +kernel)
  have h8 := step h7 (show next w7 w8 = w9 by decide +kernel)
  have h9 := step h8 (show next w8 w9 = w10 by decide +kernel)
  have h10 := step h9 (show next w9 w10 = w11 by decide +kernel)
  have ff : F b = E b listF := by
    simp only [F, E, listF, Int.cast_neg, Int.cast_ofNat]
    ring
  have eq : listF = plus w11 [-5,6] := by decide +kernel
  rw [ff,eq,Eplus,show run b b 1 10 = (E b w10,E b w11) from h10]
  simp only [E, Int.cast_neg, Int.cast_ofNat]
  ring

private theorem diff (p : ℕ) [Fact p.Prime] :
    derivative (F (X : (ZMod p)[X])) = G X := by
  unfold F G
  simp only [derivative_mul, derivative_ofNat, derivative_X_pow, derivative_X,
    map_add,map_sub,map_natCast]
  norm_num
  ring

private theorem deg (p : ℕ) [Fact p.Prime] (hp : threshold ≤ p) :
    (F (X : (ZMod p)[X])).natDegree = 10 := by
  unfold F
  compute_degree!
  have hn : ((58622889524776164:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) hp)
  exact hn

end Backward

open Backward in
theorem backward (p : ℕ) [Fact p.Prime] (hp : threshold ≤ p) :
    ∃ f : (ZMod p)[X], 0<f.natDegree ∧ f.natDegree≤14 ∧ Squarefree f ∧
      ∀ b c y : ℕ, b%4=3 → 7*b=y+4 → 6*b=c+5 →
      f.eval (b:ZMod p) = (((walk c y b 1 10).2+c : ℕ) : ZMod p) := by
  refine ⟨F X, by rw [deg p hp]; decide, by rw [deg p hp]; decide, ?_, ?_⟩
  · apply sep (a:=A X) (b:=B X) (n:=2666826018830576066069855315288858) _ (by decide) (lt_of_lt_of_le (by decide) hp)
    rw [diff p]
    exact bezout X
  · intro b c y bm ey ec
    have h : eval (b:ZMod p) (F X) = F (b:ZMod p) := by
      unfold F
      simp only [eval_mul,eval_sub,eval_add,eval_X,eval_ofNat,eval_pow]
    have hc : 6*(b:ZMod p)-5 = c := sub_eq_iff_eq_add.mpr (by simpa using congrArg (Nat.cast : ℕ → ZMod p) ec)
    have r := fromNat (R:=ZMod p) bm ey ec (by omega) (by omega) (swap (seed bm ey ec)) 10
    rw [Nat.cast_one] at r
    rw [h,calcRun,r,hc,Nat.cast_add]

#print axioms backward

namespace Forward
private def F (x : R) : R :=
  9387480337647754305649*x^14
  - 77015655014987698589202*x^13
  + 292990259917663375427913*x^12
  - 685018999932987956945030*x^11
  + 1099562673248688181560398*x^10
  - 1281719210554448960999964*x^9
  + 1118778586564154101255033*x^8
  - 742792013613745700580766*x^7
  + 376899914321518399021378*x^6
  - 145427701426801041184132*x^5
  + 41997691152188567174470*x^4
  - 8800799711728903456676*x^3
  + 1264815285625375655248*x^2
  - 111561825530521436106*x
  + 4555246369485871804

private def G (x : R) : R :=
  131424724727068560279086*x^13
  - 1001203515194840081659626*x^12
  + 3515883119011960505134956*x^11
  - 7535208999262867526395330*x^10
  + 10995626732486881815603980*x^9
  - 11535472894990040648999676*x^8
  + 8950228692513232810040264*x^7
  - 5199544095296219904065362*x^6
  + 2261399485929110394128268*x^5
  - 727138507134005205920660*x^4
  + 167990764608754268697880*x^3
  - 26402399135186710370028*x^2
  + 2529630571250751310496*x
  - 111561825530521436106

private def listF : List ℤ := [4555246369485871804, -111561825530521436106, 1264815285625375655248, -8800799711728903456676, 41997691152188567174470, -145427701426801041184132, 376899914321518399021378, -742792013613745700580766, 1118778586564154101255033, -1281719210554448960999964, 1099562673248688181560398, -685018999932987956945030, 292990259917663375427913, -77015655014987698589202, 9387480337647754305649]
private def listG : List ℤ := [-111561825530521436106, 2529630571250751310496, -26402399135186710370028, 167990764608754268697880, -727138507134005205920660, 2261399485929110394128268, -5199544095296219904065362, 8950228692513232810040264, -11535472894990040648999676, 10995626732486881815603980, -7535208999262867526395330, 3515883119011960505134956, -1001203515194840081659626, 131424724727068560279086]
private def listA : List ℤ := [95858178786558556412333770771258053597628047969942344917954267966, -2008080353524166993108063726165178865412047177052903111276163051174, 19219217973228529993273823698460827023676545563167384779726946027926, -111161350759890333888905793600971448198136416956997241801396094144446, 432843942966249186256223208335452072412401108292662665729968371984120, -1195626554373674495665640085761671440443033247371691837774337492067344, 2402797748789922712346820280842077489661632560412159416256595058198198, -3540358821401365502387791180862630170998723811901617153608556975178542, 3796373802003275438168863328764328417296306842446046929256997351111000, -2889672222171116037294242578133101391969720236628298415210969380102896, 1482183446212312374375154054947191533541597590068414359018579366056484, -460029464575289951134558849725931102916340369172985511225861141368486, 65343860065655454790306150882880175263050320488105041352147148699392]
private def listB : List ℤ := [3914041553430266405680982260818218460410576774278353617735795883, -89101580576627919236303268288882702849084168471406544059324855154, 932954464806958828429134396100865462335086818071741057545121242768, -5951222775553928773972770571358342902610043032778199224257800303638, 25810313285908853359275657598870646308792547717728817638236770278366, -80387877331719694893152868065020323657577292882722534728159429756808, 185021706755114069083690792860476167373230395620527077714614659178349, -318686655994328660403673876833652473235268914650231176317836700853766, 410850295831887439644962245360611486166056783173179651446003236470365, -391604859814353518686337364571732333799280797450339574770436849825735, 268273540815397004758297092065107739030580399815589829786046217819364, -125100011022596036252205124665293494767956642237413711444075831056361, 35594381970537525958351774632122716269924585806839471816378997996245, -4667418576118246770736153634491441090217880034864645810867653478528]
private def A (x:R) : R := E x listA
private def B (x:R) : R := E x listB
private def w0 : List ℤ := [1]
private def w1 : List ℤ := [0, 1]
private def w2 : List ℤ := [9, -42, 49]
private def w3 : List ℤ := [-260, 1688, -3528, 2401]
private def w4 : List ℤ := [7801, -63350, 188503, -244902, 117649]
private def w5 : List ℤ := [-233760, 2281049, -8755712, 16581306, -15529668, 5764801]
private def w6 : List ℤ := [7005009, -79822372, 374254258, -926224166, 1278256385, -933897762, 282475249]
private def w7 : List ℤ := [-209916500, 2735635540, -15130168256, 46108602316, -83717146016, 90645730924, -54235247808, 13841287201]
private def w8 : List ℤ := [6290490001, -92275152340, 587576934882, -2123710089858, 4769557637579, -6820578184742, 6068415774267, -3072765758622, 678223072849]
private def w9 : List ℤ := [-188504783520, 3073752944697, -22133660342864, 92456463902642, -247064806384396, 438235024052707, -516206569032560, 389521504410542, -170912214357948, 33232930569601]
private def w10 : List ℤ := [5648853015609, -101357047581062, 814036127641191, -3856119563789738, 11937541365123759, -25246405656231872, 36953644833785176, -36976694249153078, 24213241923782149, -9371686420627482, 1628413597910449]
private def w11 : List ℤ := [-169277085684740, 3314431472251992, -29365445500364904, 155478900704207857, -546829034773025536, 1341893461553967644, -2345167015599884448, 2919639902825655422, -2538084363707607344, 1467566213953580160, -508065042548060088, 79792266297612001]
private def w12 : List ℤ := [5072663717526601, -107626164318530970, 1042556471023653537, -6099417731080326268, 24011399636331827314, -67026180144841048712, 136070836439307162820, -202465404154914847534, 219180672907761553849, -168383748553859537174, 87151067346569320031, -27288955073783304342, 3909821048582988049]
private def w13 : List ℤ := [-152010634440113280, 3474031020242480545, -36521010736817258736, 233912320111864603496, -1018666628878117781016, 3186002093063937032102, -7364062753260826387040, 12738513470270670748778, -16493686906459966537292, 15789897862882148673661, -10864827634493648862368, 5088991159929098199778, -1454453430072871554228, 191581231380566414401]
private def w14 : List ℤ := [4555246369485871809, -111561825530521436112, 1264815285625375655248, -8800799711728903456676, 41997691152188567174470, -145427701426801041184132, 376899914321518399021378, -742792013613745700580766, 1118778586564154101255033, -1281719210554448960999964, 1099562673248688181560398, -685018999932987956945030, 292990259917663375427913, -77015655014987698589202, 9387480337647754305649]
private theorem bezout (x : R) : A x * F x + B x * G x = 4673270067912080233343132287355989728688097479066 := by
  have ff : F x = E x listF := by
    simp only [F, E, listF, Int.cast_neg, Int.cast_ofNat]
    ring
  have gg : G x = E x listG := by
    simp only [G, E, listG, Int.cast_neg, Int.cast_ofNat]
    ring
  have eq : plus (times listA listF) (times listB listG) =
      [4673270067912080233343132287355989728688097479066,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel
  unfold A B
  rw [ff,gg,← Etimes,← Etimes,← Eplus,eq]
  simp only [E, Int.cast_zero, Int.cast_ofNat,mul_zero,add_zero]

private theorem calcRun (b : R) :
    F b = (run b 1 b 13).2 + (6*b-5) := by
  have h0 : run b 1 b 0 = (E b w0,E b w1) := by simp [run,E,w0,w1]
  have h1 := step h0 (show next w0 w1 = w2 by decide +kernel)
  have h2 := step h1 (show next w1 w2 = w3 by decide +kernel)
  have h3 := step h2 (show next w2 w3 = w4 by decide +kernel)
  have h4 := step h3 (show next w3 w4 = w5 by decide +kernel)
  have h5 := step h4 (show next w4 w5 = w6 by decide +kernel)
  have h6 := step h5 (show next w5 w6 = w7 by decide +kernel)
  have h7 := step h6 (show next w6 w7 = w8 by decide +kernel)
  have h8 := step h7 (show next w7 w8 = w9 by decide +kernel)
  have h9 := step h8 (show next w8 w9 = w10 by decide +kernel)
  have h10 := step h9 (show next w9 w10 = w11 by decide +kernel)
  have h11 := step h10 (show next w10 w11 = w12 by decide +kernel)
  have h12 := step h11 (show next w11 w12 = w13 by decide +kernel)
  have h13 := step h12 (show next w12 w13 = w14 by decide +kernel)
  have ff : F b = E b listF := by
    simp only [F, E, listF, Int.cast_neg, Int.cast_ofNat]
    ring
  have eq : listF = plus w14 [-5,6] := by decide +kernel
  rw [ff,eq,Eplus,show run b 1 b 13 = (E b w13,E b w14) from h13]
  simp only [E, Int.cast_neg, Int.cast_ofNat]
  ring

private theorem diff (p : ℕ) [Fact p.Prime] :
    derivative (F (X : (ZMod p)[X])) = G X := by
  unfold F G
  simp only [derivative_mul, derivative_ofNat, derivative_X_pow, derivative_X,
    map_add,map_sub,map_natCast]
  norm_num
  ring

private theorem deg (p : ℕ) [Fact p.Prime] (hp : threshold ≤ p) :
    (F (X : (ZMod p)[X])).natDegree = 14 := by
  unfold F
  compute_degree!
  have hn : ((9387480337647754305649:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) hp)
  exact hn

end Forward

open Forward in
theorem forward (p : ℕ) [Fact p.Prime] (hp : threshold ≤ p) :
    ∃ f : (ZMod p)[X], 0<f.natDegree ∧ f.natDegree≤14 ∧ Squarefree f ∧
      ∀ b c y : ℕ, b%4=3 → 7*b=y+4 → 6*b=c+5 →
      f.eval (b:ZMod p) = (((walk c y 1 b 13).2+c : ℕ) : ZMod p) := by
  refine ⟨F X, by rw [deg p hp]; decide, by rw [deg p hp], ?_, ?_⟩
  · apply sep (a:=A X) (b:=B X) (n:=4673270067912080233343132287355989728688097479066) _ (by decide) (lt_of_lt_of_le (by decide) hp)
    rw [diff p]
    exact bezout X
  · intro b c y bm ey ec
    have h : eval (b:ZMod p) (F X) = F (b:ZMod p) := by
      unfold F
      simp only [eval_mul,eval_sub,eval_add,eval_X,eval_ofNat,eval_pow]
    have hc : 6*(b:ZMod p)-5 = c := sub_eq_iff_eq_add.mpr (by simpa using congrArg (Nat.cast : ℕ → ZMod p) ec)
    have r := fromNat (R:=ZMod p) bm ey ec (by omega) (by omega) ((seed bm ey ec)) 13
    rw [Nat.cast_one] at r
    rw [h,calcRun,r,hc,Nat.cast_add]

#print axioms forward

end PolyRows
