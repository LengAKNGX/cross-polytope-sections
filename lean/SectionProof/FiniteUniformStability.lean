module

public import SectionProof.UniformScalarAux

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem finite_uniform_certificate_4 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (1 + z) ^ 2 * (finiteTarget 4 * (finiteDen 4 (1 + z)) ^ 2 -
      scalarDenominator 4 (1 + z) * (finiteN 4 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 4 (1 + z)) ^ 2 / 128 := by
  have heq : (1 + z) ^ 2 * (finiteTarget 4 * (finiteDen 4 (1 + z)) ^ 2 -
      scalarDenominator 4 (1 + z) * (finiteN 4 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 4 (1 + z)) ^ 2 / 128 =
      z ^ 2 * ((337757824 / 3 : ℝ) + z * ((28067205184 / 9 : ℝ) + z * ((433438246768 / 27 : ℝ) + z * ((3318235051504 / 81 : ℝ) + z * ((15781534003216 / 243 : ℝ) + z * ((51459460183900 / 729 : ℝ) + z * ((242504088606977 / 4374 : ℝ) + z * ((23646922219757 / 729 : ℝ) + z * ((566433271752989 / 39366 : ℝ) + z * ((32048671687568 / 6561 : ℝ) + z * ((200477363040815 / 157464 : ℝ) + z * ((10010466137753 / 39366 : ℝ) + z * ((12174106640587 / 314928 : ℝ) + z * ((695777375537 / 157464 : ℝ) + z * ((3756995027741 / 10077696 : ℝ) + z * ((28463608015 / 1259712 : ℝ) + z * ((4753957111 / 5038848 : ℝ) + z * ((3505973 / 139968 : ℝ) + z * ((3366005 / 10077696 : ℝ)))))))))))))))))))) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [heq]
  positivity

theorem finite_uniform_certificate_5 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (1 + z) ^ 2 * (finiteTarget 5 * (finiteDen 5 (1 + z)) ^ 2 -
      scalarDenominator 5 (1 + z) * (finiteN 5 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 5 (1 + z)) ^ 2 / 128 := by
  have heq : (1 + z) ^ 2 * (finiteTarget 5 * (finiteDen 5 (1 + z)) ^ 2 -
      scalarDenominator 5 (1 + z) * (finiteN 5 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 5 (1 + z)) ^ 2 / 128 =
      z ^ 2 * ((424514986379675 / 896 : ℝ) + z * ((96951799530192025 / 12544 : ℝ) + z * ((3655373074943885025 / 87808 : ℝ) + z * ((150331117596825399225 / 1229312 : ℝ) + z * ((656501029860919221325 / 2809856 : ℝ) + z * ((305233057562254993140325 / 963780608 : ℝ) + z * ((77160838812082604633175 / 240945152 : ℝ) + z * ((11772216615601309615800425 / 47225249792 : ℝ) + z * ((201620685225269204803598275 / 1322306994176 : ℝ) + z * ((171918020750121682485918425 / 2314037239808 : ℝ) + z * ((942455268644072487620672075 / 32396521357312 : ℝ) + z * ((21295919045995452247907375 / 2314037239808 : ℝ) + z * ((152763101195083650431534025 / 64793042714624 : ℝ) + z * ((3961312692349769995341025 / 8099130339328 : ℝ) + z * ((82957101744338832456325 / 1012391292416 : ℝ) + z * ((178600520336350351764325 / 16198260678656 : ℝ) + z * ((10929968636220830361875 / 9256148959232 : ℝ) + z * ((1607743430225341654075 / 16198260678656 : ℝ) + z * ((29660706438632375025 / 4628074479616 : ℝ) + z * ((4977994020759100475 / 16198260678656 : ℝ) + z * ((669625250140721675 / 64793042714624 : ℝ) + z * ((3536304542282825 / 16198260678656 : ℝ) + z * ((35464593535075 / 16198260678656 : ℝ)))))))))))))))))))))))) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [heq]
  positivity

theorem finite_uniform_certificate_6 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (1 + z) ^ 2 * (finiteTarget 6 * (finiteDen 6 (1 + z)) ^ 2 -
      scalarDenominator 6 (1 + z) * (finiteN 6 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 6 (1 + z)) ^ 2 / 128 := by
  have heq : (1 + z) ^ 2 * (finiteTarget 6 * (finiteDen 6 (1 + z)) ^ 2 -
      scalarDenominator 6 (1 + z) * (finiteN 6 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 6 (1 + z)) ^ 2 / 128 =
      z ^ 2 * ((946405854141093 / 1 : ℝ) + z * ((65541839480535555 / 4 : ℝ) + z * ((12758128811163506961 / 128 : ℝ) + z * ((86580467262560974887 / 256 : ℝ) + z * ((776699037984808032525 / 1024 : ℝ) + z * ((10035099341185563827163 / 8192 : ℝ) + z * ((785616830998030967768505 / 524288 : ℝ) + z * ((751848208320315255242049 / 524288 : ℝ) + z * ((18413367851174768703766449 / 16777216 : ℝ) + z * ((45773241738552951330136455 / 67108864 : ℝ) + z * ((747161518807341627467083983 / 2147483648 : ℝ) + z * ((630366588674471116338269931 / 4294967296 : ℝ) + z * ((1768183357282621486134706287 / 34359738368 : ℝ) + z * ((129229363511537296691865573 / 8589934592 : ℝ) + z * ((252366459293793045252350439 / 68719476736 : ℝ) + z * ((12859257044351480197071087 / 17179869184 : ℝ) + z * ((69917750948831552610582177 / 549755813888 : ℝ) + z * ((4935586556974255059077127 / 274877906944 : ℝ) + z * ((1151912213487074582064747 / 549755813888 : ℝ) + z * ((220477723115933240042211 / 1099511627776 : ℝ) + z * ((136874224030059944121249 / 8796093022208 : ℝ) + z * ((529592978153895656319 / 549755813888 : ℝ) + z * ((817165388257529299335 / 17592186044416 : ℝ) + z * ((14792894256082999419 / 8796093022208 : ℝ) + z * ((6056920636620588783 / 140737488355328 : ℝ) + z * ((48887917732903239 / 70368744177664 : ℝ) + z * ((749685970130823 / 140737488355328 : ℝ)))))))))))))))))))))))))))) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [heq]
  positivity

theorem finite_uniform_certificate_7 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (1 + z) ^ 2 * (finiteTarget 7 * (finiteDen 7 (1 + z)) ^ 2 -
      scalarDenominator 7 (1 + z) * (finiteN 7 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 7 (1 + z)) ^ 2 / 128 := by
  have heq : (1 + z) ^ 2 * (finiteTarget 7 * (finiteDen 7 (1 + z)) ^ 2 -
      scalarDenominator 7 (1 + z) * (finiteN 7 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 7 (1 + z)) ^ 2 / 128 =
      z ^ 2 * ((34020487459176271215043 / 18432 : ℝ) + z * ((24783048879449156039589391 / 663552 : ℝ) + z * ((1554253654421366844668995153 / 5971968 : ℝ) + z * ((54418325056498211443503851899 / 53747712 : ℝ) + z * ((422029963691518763913266919313 / 161243136 : ℝ) + z * ((85472861031170258541882787065349 / 17414258688 : ℝ) + z * ((22959592484464391922630044826245 / 3265173504 : ℝ) + z * ((5612856543531455103345126420848465 / 705277476864 : ℝ) + z * ((123246152536796893210897812700297763 / 16926659444736 : ℝ) + z * ((10006538994019169036259229709146908919 / 1828079220031488 : ℝ) + z * ((56296030562871535249199692415136529999 / 16452712980283392 : ℝ) + z * ((132827719742794121807672957851009822169 / 74037208411275264 : ℝ) + z * ((1058218046676626837510117058156018823399 / 1332669751402954752 : ℝ) + z * ((1191563756710489749544149292506434395703 / 3998009254208864256 : ℝ) + z * ((10272640045947456331102083542738234510593 / 107946249863639334912 : ℝ) + z * ((77664155718680761125603795881388031591 / 2998506940656648192 : ℝ) + z * ((40578361387504468830672188998198161331 / 6746640616477458432 : ℝ) + z * ((128631114412811762856105060601520584865 / 107946249863639334912 : ℝ) + z * ((21721236849146829128168161901006524333 / 107946249863639334912 : ℝ) + z * ((1559943591756082774092492248539176007 / 53973124931819667456 : ℝ) + z * ((31659800957351429515056883735800103 / 8995520821969944576 : ℝ) + z * ((39036756543188869781607902978949071 / 107946249863639334912 : ℝ) + z * ((1120704417651279845719628541743369 / 35982083287879778304 : ℝ) + z * ((30064549579606624433298299463265 / 13493281232954916864 : ℝ) + z * ((588040477281850298214791606653 / 4497760410984972288 : ℝ) + z * ((41715856146997074970355328761 / 6746640616477458432 : ℝ) + z * ((6202372118453501776939780081 / 26986562465909833728 : ℝ) + z * ((174452808700022479876643219 / 26986562465909833728 : ℝ) + z * ((13962742644308022783144745 / 107946249863639334912 : ℝ) + z * ((14762496542781590493919 / 8995520821969944576 : ℝ) + z * ((267908141095714682521 / 26986562465909833728 : ℝ)))))))))))))))))))))))))))))))) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [heq]
  positivity

theorem finite_uniform_certificate_8 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (1 + z) ^ 2 * (finiteTarget 8 * (finiteDen 8 (1 + z)) ^ 2 -
      scalarDenominator 8 (1 + z) * (finiteN 8 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 8 (1 + z)) ^ 2 / 128 := by
  have heq : (1 + z) ^ 2 * (finiteTarget 8 * (finiteDen 8 (1 + z)) ^ 2 -
      scalarDenominator 8 (1 + z) * (finiteN 8 (1 + z)) ^ 2) -
        z ^ 2 * (finiteDen 8 (1 + z)) ^ 2 / 128 =
      z ^ 2 * ((18315486469150908975104 / 5 : ℝ) + z * ((2368730202906067433931776 / 25 : ℝ) + z * ((19146955006544588115397376 / 25 : ℝ) + z * ((2126094063703468314727411968 / 625 : ℝ) + z * ((6261766096834399078624518016 / 625 : ℝ) + z * ((335276931679508584224300203296 / 15625 : ℝ) + z * ((2755725480297771588106617662004 / 78125 : ℝ) + z * ((3600342597604161719542156433656 / 78125 : ℝ) + z * ((95733544718718442887305326419704 / 1953125 : ℝ) + z * ((84332820190487275600281430812958 / 1953125 : ℝ) + z * ((3115770348135288671727811807400951 / 97656250 : ℝ) + z * ((9748437880014017384523545632418019 / 488281250 : ℝ) + z * ((2601545282538605675807927367785659 / 244140625 : ℝ) + z * ((238165317799943459651256484524894557 / 48828125000 : ℝ) + z * ((1502027311607001746108292869383080609 / 781250000000 : ℝ) + z * ((798982367576119279477193523379416279 / 1220703125000 : ℝ) + z * ((9416825659626131021614986947688555973 / 48828125000000 : ℝ) + z * ((38474706582278147758327639316894431 / 781250000000 : ℝ) + z * ((4260084081373782747535152690299680763 / 390625000000000 : ℝ) + z * ((818109382745628777461941777142347367 / 390625000000000 : ℝ) + z * ((13615749248693337911941042427633673 / 39062500000000 : ℝ) + z * ((39224206622129142195713376397662137 / 781250000000000 : ℝ) + z * ((156140264871369704016844632654223 / 25000000000000 : ℝ) + z * ((2090445569106194418875232758575161 / 3125000000000000 : ℝ) + z * ((47993423659672424800755665791911 / 781250000000000 : ℝ) + z * ((6012614738748561997965021957199 / 1250000000000000 : ℝ) + z * ((15937331100298553078723286961679 / 50000000000000000 : ℝ) + z * ((17699974804022874365369772951 / 1000000000000000 : ℝ) + z * ((81275039278001496800622598031 / 100000000000000000 : ℝ) + z * ((3030186666160367445284441519 / 100000000000000000 : ℝ) + z * ((228824775766762958573397057 / 256000000000000000 : ℝ) + z * ((32113053891438768319307503 / 1600000000000000000 : ℝ) + z * ((41253688548244439603279 / 128000000000000000 : ℝ) + z * ((5274552310677860701171 / 1600000000000000000 : ℝ) + z * ((103297104130938445121 / 6400000000000000000 : ℝ)))))))))))))))))))))))))))))))))))) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [heq]
  positivity

theorem finite_uniform_polynomial (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) :
    (tau - 1) ^ 2 * (finiteDen m tau) ^ 2 / 128 ≤
      tau ^ 2 * (finiteTarget m * (finiteDen m tau) ^ 2 -
        scalarDenominator m tau * (finiteN m tau) ^ 2) := by
  have hz : 0 ≤ tau - 1 := by linarith
  have heq : 1 + (tau - 1) = tau := by ring
  have hc : 0 ≤ (1 + (tau - 1)) ^ 2 *
      (finiteTarget m * (finiteDen m (1 + (tau - 1))) ^ 2 -
        scalarDenominator m (1 + (tau - 1)) * (finiteN m (1 + (tau - 1))) ^ 2) -
      (tau - 1) ^ 2 * (finiteDen m (1 + (tau - 1))) ^ 2 / 128 := by
    interval_cases m
    · exact finite_uniform_certificate_4 _ hz
    · exact finite_uniform_certificate_5 _ hz
    · exact finite_uniform_certificate_6 _ hz
    · exact finite_uniform_certificate_7 _ hz
    · exact finite_uniform_certificate_8 _ hz
  rw [heq] at hc
  linarith

theorem scalarSectionIntegral_finite_le_half_pi (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) :
    scalarSectionIntegral m 1 ≤ Real.pi / 2 := by
  have hT : finiteTarget m ≤ 1 := by interval_cases m <;> norm_num [finiteTarget]
  have hs := finite_scalar_one_sq m hm4 hm8
  have hh := mul_le_mul_of_nonneg_left hT (sq_nonneg (Real.pi / 2))
  nlinarith [scalarSectionIntegral_nonneg m 1, Real.pi_pos]

theorem finite_uniform_shape_gap (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) :
    Real.pi / 512 * scalarShapeError m tau ≤ scalarSectionIntegral m 1 - scalarSectionIntegral m tau := by
  have hm1 : 1 ≤ m := by omega
  have hC := finite_uniform_polynomial m hm4 hm8 tau htau
  have hPhi := scalarSectionIntegral_nonneg m tau
  have hbound := finite_scalar_large_bound m hm4 hm8 tau htau
  have hP := scalarSectionIntegral_finite_le_half_pi m hm4 hm8
  have hden : 0 < finiteDen m tau := finiteDen_pos m hm1 tau htau
  have hsq := scalarSectionIntegral_finite_sq m hm1 hm8 tau htau
  have hs1 := finite_scalar_one_sq m hm4 hm8
  have hpoly : (Real.pi / 2) ^ 2 * (tau - 1) ^ 2 / 128 ≤
      tau ^ 2 * ((scalarSectionIntegral m 1) ^ 2 - (scalarSectionIntegral m tau) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left hC (sq_nonneg (Real.pi / 2))
    have hmul : (scalarSectionIntegral m tau) ^ 2 * (finiteDen m tau) ^ 2 =
        (Real.pi / 2) ^ 2 * (scalarDenominator m tau * (finiteN m tau) ^ 2) := by
      rw [hsq]
      field_simp
    have hmul1 := congrArg (fun x : ℝ => x * (finiteDen m tau) ^ 2) hs1
    have hh2 : (finiteDen m tau) ^ 2 * ((Real.pi / 2) ^ 2 * (tau - 1) ^ 2 / 128) ≤
        (finiteDen m tau) ^ 2 * (tau ^ 2 *
          ((scalarSectionIntegral m 1) ^ 2 - (scalarSectionIntegral m tau) ^ 2)) := by
      nlinarith [hmul, hmul1, hh]
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hden)).mp hh2
  have hgap : 0 ≤ scalarSectionIntegral m 1 - scalarSectionIntegral m tau := sub_nonneg.mpr hbound
  have hsum : scalarSectionIntegral m 1 + scalarSectionIntegral m tau ≤ Real.pi := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg tau) hgap)
  have hstep : Real.pi / 512 * (tau - 1) ^ 2 ≤
      tau ^ 2 * (scalarSectionIntegral m 1 - scalarSectionIntegral m tau) := by
    have hh : Real.pi * (Real.pi / 512 * (tau - 1) ^ 2) ≤
        Real.pi * (tau ^ 2 * (scalarSectionIntegral m 1 - scalarSectionIntegral m tau)) := by
      nlinarith [hpoly,hprod]
    exact (mul_le_mul_iff_right₀ Real.pi_pos).mp hh
  have hD : tau ^ 2 ≤ scalarDenominator m tau := by
    unfold scalarDenominator
    have hm0 := Nat.cast_nonneg (α := ℝ) m
    nlinarith [sq_nonneg (tau + (m : ℝ))]
  have htarget : Real.pi / 512 * (tau - 1) ^ 2 ≤
      scalarDenominator m tau * (scalarSectionIntegral m 1 - scalarSectionIntegral m tau) :=
    hstep.trans (mul_le_mul_of_nonneg_right hD hgap)
  unfold scalarShapeError
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (scalarDenominator_pos m hm1 tau)).2 (by simpa only [mul_comm] using htarget)

#print axioms finite_uniform_polynomial
#print axioms finite_uniform_shape_gap

end SectionProof
