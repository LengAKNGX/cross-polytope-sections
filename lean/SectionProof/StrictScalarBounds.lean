module

public import SectionProof.AllDimensions

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def finiteGapCoefficient (m : ℕ) : ℝ :=
  match m with
  | 1 => 12
  | 2 => 6224
  | 3 => 1155195
  | 4 => (6142510720 / 3 : ℝ)
  | 5 => (2904873652798875 / 896 : ℝ)
  | 6 => 6012955434932901
  | 7 => (248239820313568531347907 / 18432 : ℝ)
  | 8 => (182155486469150908975104 / 5 : ℝ)
  | _ => 0

theorem finite_gap_certificate_1 (z : ℝ) (hz : 0 ≤ z) :
    12 ≤ finiteTarget 1 * (finiteDen 1 (1 + z)) ^ 2 -
      scalarDenominator 1 (1 + z) * (finiteN 1 (1 + z)) ^ 2 := by
  have he : finiteTarget 1 * (finiteDen 1 (1 + z)) ^ 2 -
      scalarDenominator 1 (1 + z) * (finiteN 1 (1 + z)) ^ 2 =
      12 + (36 * z +
        (77 / 2 : ℝ) * z ^ 2 +
        17 * z ^ 3 +
        (5 / 2 : ℝ) * z ^ 4) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_2 (z : ℝ) (hz : 0 ≤ z) :
    6224 ≤ finiteTarget 2 * (finiteDen 2 (1 + z)) ^ 2 -
      scalarDenominator 2 (1 + z) * (finiteN 2 (1 + z)) ^ 2 := by
  have he : finiteTarget 2 * (finiteDen 2 (1 + z)) ^ 2 -
      scalarDenominator 2 (1 + z) * (finiteN 2 (1 + z)) ^ 2 =
      6224 + (24896 * z +
        44040 * z ^ 2 +
        44336 * z ^ 3 +
        27384 * z ^ 4 +
        10496 * z ^ 5 +
        2416 * z ^ 6 +
        304 * z ^ 7 +
        16 * z ^ 8) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_3 (z : ℝ) (hz : 0 ≤ z) :
    1155195 ≤ finiteTarget 3 * (finiteDen 3 (1 + z)) ^ 2 -
      scalarDenominator 3 (1 + z) * (finiteN 3 (1 + z)) ^ 2 := by
  have he : finiteTarget 3 * (finiteDen 3 (1 + z)) ^ 2 -
      scalarDenominator 3 (1 + z) * (finiteN 3 (1 + z)) ^ 2 =
      1155195 + (5775975 * z +
        (232328007 / 16 : ℝ) * z ^ 2 +
        (746403543 / 32 : ℝ) * z ^ 3 +
        (817397955 / 32 : ℝ) * z ^ 4 +
        (623838501 / 32 : ℝ) * z ^ 5 +
        (334546839 / 32 : ℝ) * z ^ 6 +
        3937185 * z ^ 7 +
        (8242551 / 8 : ℝ) * z ^ 8 +
        (365463 / 2 : ℝ) * z ^ 9 +
        20889 * z ^ 10 +
        1386 * z ^ 11 +
        (81 / 2 : ℝ) * z ^ 12) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_4 (z : ℝ) (hz : 0 ≤ z) :
    (6142510720 / 3 : ℝ) * z ^ 2 ≤ finiteTarget 4 * (finiteDen 4 (1 + z)) ^ 2 -
      scalarDenominator 4 (1 + z) * (finiteN 4 (1 + z)) ^ 2 := by
  have he : finiteTarget 4 * (finiteDen 4 (1 + z)) ^ 2 -
      scalarDenominator 4 (1 + z) * (finiteN 4 (1 + z)) ^ 2 =
      (6142510720 / 3 : ℝ) * z ^ 2 + ((95697692992 / 9 : ℝ) * z ^ 3 +
        (680487179632 / 27 : ℝ) * z ^ 4 +
        (2924959007248 / 81 : ℝ) * z ^ 5 +
        (8486956827328 / 243 : ℝ) * z ^ 6 +
        (17589104170060 / 729 : ℝ) * z ^ 7 +
        (53768535593969 / 4374 : ℝ) * z ^ 8 +
        (10290522739186 / 2187 : ℝ) * z ^ 9 +
        (26899109882062 / 19683 : ℝ) * z ^ 10 +
        (5949673563538 / 19683 : ℝ) * z ^ 11 +
        (8002942489247 / 157464 : ℝ) * z ^ 12 +
        (507634926667 / 78732 : ℝ) * z ^ 13 +
        (191540523829 / 314928 : ℝ) * z ^ 14 +
        (3273693619 / 78732 : ℝ) * z ^ 15 +
        (19816442237 / 10077696 : ℝ) * z ^ 16 +
        (294169855 / 5038848 : ℝ) * z ^ 17 +
        (8404853 / 10077696 : ℝ) * z ^ 18) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_5 (z : ℝ) (hz : 0 ≤ z) :
    (2904873652798875 / 896 : ℝ) * z ^ 2 ≤ finiteTarget 5 * (finiteDen 5 (1 + z)) ^ 2 -
      scalarDenominator 5 (1 + z) * (finiteN 5 (1 + z)) ^ 2 := by
  have he : finiteTarget 5 * (finiteDen 5 (1 + z)) ^ 2 -
      scalarDenominator 5 (1 + z) * (finiteN 5 (1 + z)) ^ 2 =
      (2904873652798875 / 896 : ℝ) * z ^ 2 + ((258690486560905125 / 12544 : ℝ) * z ^ 3 +
        (5355879410557525125 / 87808 : ℝ) * z ^ 4 +
        (136907836575427177475 / 1229312 : ℝ) * z ^ 5 +
        (2765027580795615818075 / 19668992 : ℝ) * z ^ 6 +
        (125494724212410292935775 / 963780608 : ℝ) * z ^ 7 +
        (88385968746444960525875 / 963780608 : ℝ) * z ^ 8 +
        (593069375518304040190125 / 11806312448 : ℝ) * z ^ 9 +
        (28713728555658216124117775 / 1322306994176 : ℝ) * z ^ 10 +
        (34605114901755814378755425 / 4628074479616 : ℝ) * z ^ 11 +
        (133597901713467217255496475 / 64793042714624 : ℝ) * z ^ 12 +
        (923983565362124462550125 / 2024782584832 : ℝ) * z ^ 13 +
        (2623701651817941437816375 / 32396521357312 : ℝ) * z ^ 14 +
        (185939905590193164368675 / 16198260678656 : ℝ) * z ^ 15 +
        (5966397014922316980475 / 4628074479616 : ℝ) * z ^ 16 +
        (262003647088286036275 / 2314037239808 : ℝ) * z ^ 17 +
        (70493089800353717125 / 9256148959232 : ℝ) * z ^ 18 +
        (12290054747163535625 / 32396521357312 : ℝ) * z ^ 19 +
        (856197519549743975 / 64793042714624 : ℝ) * z ^ 20 +
        (4667590014956675 / 16198260678656 : ℝ) * z ^ 21 +
        (48119484690275 / 16198260678656 : ℝ) * z ^ 22) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_6 (z : ℝ) (hz : 0 ≤ z) :
    6012955434932901 * z ^ 2 ≤ finiteTarget 6 * (finiteDen 6 (1 + z)) ^ 2 -
      scalarDenominator 6 (1 + z) * (finiteN 6 (1 + z)) ^ 2 := by
  have he : finiteTarget 6 * (finiteDen 6 (1 + z)) ^ 2 -
      scalarDenominator 6 (1 + z) * (finiteN 6 (1 + z)) ^ 2 =
      6012955434932901 * z ^ 2 + ((179567782586410203 / 4 : ℝ) * z ^ 3 +
        (20174611001757224913 / 128 : ℝ) * z ^ 4 +
        (88556575678598365731 / 256 : ℝ) * z ^ 5 +
        (544959931406973159789 / 1024 : ℝ) * z ^ 6 +
        (4997619175398307283115 / 8192 : ℝ) * z ^ 7 +
        (283539703876326771316281 / 524288 : ℝ) * z ^ 8 +
        (199159067908702648100367 / 524288 : ℝ) * z ^ 9 +
        (3606076395524921078625489 / 16777216 : ℝ) * z ^ 10 +
        (6650469998367120180949887 / 67108864 : ℝ) * z ^ 11 +
        (80585821791306940430706831 / 2147483648 : ℝ) * z ^ 12 +
        (50386789648621818368232687 / 4294967296 : ℝ) * z ^ 13 +
        (104365799870994215239444623 / 34359738368 : ℝ) * z ^ 14 +
        (11203543723592394205344639 / 17179869184 : ℝ) * z ^ 15 +
        (7974537966469569866675409 / 68719476736 : ℝ) * z ^ 16 +
        (586687676138419470951951 / 34359738368 : ℝ) * z ^ 17 +
        (1136951674811252019746361 / 549755813888 : ℝ) * z ^ 18 +
        (28135490163057274503339 / 137438953472 : ℝ) * z ^ 19 +
        (4503299538019347761517 / 274877906944 : ℝ) * z ^ 20 +
        (1147142328136837124643 / 1099511627776 : ℝ) * z ^ 21 +
        (454212326354508858321 / 8796093022208 : ℝ) * z ^ 22 +
        (8423331134240608155 / 4398046511104 : ℝ) * z ^ 23 +
        (881683190839180557 / 17592186044416 : ℝ) * z ^ 24 +
        (908015644530567 / 1099511627776 : ℝ) * z ^ 25 +
        (908015644530567 / 140737488355328 : ℝ) * z ^ 26) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_7 (z : ℝ) (hz : 0 ≤ z) :
    (248239820313568531347907 / 18432 : ℝ) * z ^ 2 ≤ finiteTarget 7 * (finiteDen 7 (1 + z)) ^ 2 -
      scalarDenominator 7 (1 + z) * (finiteN 7 (1 + z)) ^ 2 := by
  have he : finiteTarget 7 * (finiteDen 7 (1 + z)) ^ 2 -
      scalarDenominator 7 (1 + z) * (finiteN 7 (1 + z)) ^ 2 =
      (248239820313568531347907 / 18432 : ℝ) * z ^ 2 + ((76316845661695314065588023 / 663552 : ℝ) * z ^ 3 +
        (2780218804070556553853950375 / 5971968 : ℝ) * z ^ 4 +
        (31930186627573847012494388651 / 26873856 : ℝ) * z ^ 5 +
        (21622922981369564860675032559 / 10077696 : ℝ) * z ^ 6 +
        (50793043976873535036785279220397 / 17414258688 : ℝ) * z ^ 7 +
        (80991097818064493682440444776513 / 26121388032 : ℝ) * z ^ 8 +
        (3728589322248712475136218586763897 / 1410554953728 : ℝ) * z ^ 9 +
        (31134919802825247483827273480051267 / 16926659444736 : ℝ) * z ^ 10 +
        (1934037814976253751406748613350931423 / 1828079220031488 : ℝ) * z ^ 11 +
        (8350906290609693427906127270520328765 / 16452712980283392 : ℝ) * z ^ 12 +
        (30276601035500281613741265986580980185 / 148074416822550528 : ℝ) * z ^ 13 +
        (11575578259789265439637996136708780363 / 166583718925369344 : ℝ) * z ^ 14 +
        (19976610839137699908747594254056297361 / 999502313552216064 : ℝ) * z ^ 15 +
        (526214065483928801185898977866412135633 / 107946249863639334912 : ℝ) * z ^ 16 +
        (54461626219305494650994966028614688215 / 53973124931819667456 : ℝ) * z ^ 17 +
        (19129132082700879985634284962690572035 / 107946249863639334912 : ℝ) * z ^ 18 +
        (2846172436068147320040738635815861997 / 107946249863639334912 : ℝ) * z ^ 19 +
        (22361941013715881052325238765951021 / 6746640616477458432 : ℝ) * z ^ 20 +
        (37838848049048478132979581134672897 / 107946249863639334912 : ℝ) * z ^ 21 +
        (557608005667004571235378694886187 / 17991041643939889152 : ℝ) * z ^ 22 +
        (40859532968198322855976878022903 / 17991041643939889152 : ℝ) * z ^ 23 +
        (4902118305284759432759018632919 / 35982083287879778304 : ℝ) * z ^ 24 +
        (177457544578554346018600857869 / 26986562465909833728 : ℝ) * z ^ 25 +
        (26887123468933176128598148811 / 107946249863639334912 : ℝ) * z ^ 26 +
        (384806827204315440384372451 / 53973124931819667456 : ℝ) * z ^ 27 +
        (15652402561898441306049901 / 107946249863639334912 : ℝ) * z ^ 28 +
        (50404704324077175812971 / 26986562465909833728 : ℝ) * z ^ 29 +
        (309231314871639115417 / 26986562465909833728 : ℝ) * z ^ 30) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finite_gap_certificate_8 (z : ℝ) (hz : 0 ≤ z) :
    (182155486469150908975104 / 5 : ℝ) * z ^ 2 ≤ finiteTarget 8 * (finiteDen 8 (1 + z)) ^ 2 -
      scalarDenominator 8 (1 + z) * (finiteN 8 (1 + z)) ^ 2 := by
  have he : finiteTarget 8 * (finiteDen 8 (1 + z)) ^ 2 -
      scalarDenominator 8 (1 + z) * (finiteN 8 (1 + z)) ^ 2 =
      (182155486469150908975104 / 5 : ℝ) * z ^ 2 + ((8739175338214558344180736 / 25 : ℝ) * z ^ 3 +
        (39981122897769716882160384 / 25 : ℝ) * z ^ 4 +
        (2901587655359618512014874368 / 625 : ℝ) * z ^ 5 +
        (1200222398734183826508151936 / 125 : ℝ) * z ^ 6 +
        (235316971171972164796890360096 / 15625 : ℝ) * z ^ 7 +
        (1454704897369185048570119101044 / 78125 : ℝ) * z ^ 8 +
        (1454929257469930798417466431088 / 78125 : ℝ) * z ^ 9 +
        (29969923367472276752179027339204 / 1953125 : ℝ) * z ^ 10 +
        (824612064470178085419468614294 / 78125 : ℝ) * z ^ 11 +
        (597782039593589620570188904705751 / 97656250 : ℝ) * z ^ 12 +
        (1472263430259508144949977746023009 / 488281250 : ℝ) * z ^ 13 +
        (123877029816046191772990943999309 / 97656250 : ℝ) * z ^ 14 +
        (22347938281343573383267765923284657 / 48828125000 : ℝ) * z ^ 15 +
        (22196046462825492731959361568699917 / 156250000000 : ℝ) * z ^ 16 +
        (371160769395832487669074806290909207 / 9765625000000 : ℝ) * z ^ 17 +
        (857126305744095332373876789121479681 / 97656250000000 : ℝ) * z ^ 18 +
        (170939681565906304352453273459752443 / 97656250000000 : ℝ) * z ^ 19 +
        (23549048086408933284003869227148499 / 78125000000000 : ℝ) * z ^ 20 +
        (3498305621324751362417998206370521 / 78125000000000 : ℝ) * z ^ 21 +
        (89506999519328603008443843075561 / 15625000000000 : ℝ) * z ^ 22 +
        (491703358936096270689010026400827 / 781250000000000 : ℝ) * z ^ 23 +
        (184868333287682234904730255459059 / 3125000000000000 : ℝ) * z ^ 24 +
        (2957333805411853261946428410747 / 625000000000000 : ℝ) * z ^ 25 +
        (199843411100026335765624720223 / 625000000000000 : ℝ) * z ^ 26 +
        (22598716343950131009666254813 / 1250000000000000 : ℝ) * z ^ 27 +
        (42206703692435736700008958799 / 50000000000000000 : ℝ) * z ^ 28 +
        (199773874283375560227567179 / 6250000000000000 : ℝ) * z ^ 29 +
        (19131760492401094664506141 / 20000000000000000 : ℝ) * z ^ 30 +
        (435421580469506999661049 / 20000000000000000 : ℝ) * z ^ 31 +
        (453168220047838381977989 / 1280000000000000000 : ℝ) * z ^ 32 +
        (11725807517224782957221 / 3200000000000000000 : ℝ) * z ^ 33 +
        (116097104130938445121 / 6400000000000000000 : ℝ) * z ^ 34) := by
    norm_num [finiteTarget, finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem finiteGapCoefficient_pos (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) : 0 < finiteGapCoefficient m := by
  interval_cases m <;> norm_num [finiteGapCoefficient]

theorem finite_polynomial_gap_lower (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (z : ℝ) (hz : 0 ≤ z) :
    finiteGapCoefficient m * (if m ≤ 3 then 1 else z ^ 2) ≤
      finiteTarget m * (finiteDen m (1 + z)) ^ 2 - scalarDenominator m (1 + z) * (finiteN m (1 + z)) ^ 2 := by
  interval_cases m
  · simpa [finiteGapCoefficient] using finite_gap_certificate_1 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_2 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_3 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_4 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_5 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_6 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_7 z hz
  · simpa [finiteGapCoefficient] using finite_gap_certificate_8 z hz

theorem finite_polynomial_gap_pos (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) (hstrict : m ≤ 3 ∨ 1 < tau) :
    0 < finiteTarget m * (finiteDen m tau) ^ 2 - scalarDenominator m tau * (finiteN m tau) ^ 2 := by
  have hz : 0 ≤ tau - 1 := by linarith
  have hl := finite_polynomial_gap_lower m hm1 hm8 (tau - 1) hz
  rw [show 1 + (tau - 1) = tau by ring] at hl
  have hp : 0 < finiteGapCoefficient m * (if m ≤ 3 then 1 else (tau - 1) ^ 2) := by
    split_ifs with hm3
    · simpa using finiteGapCoefficient_pos m hm1 hm8
    · have ht : 0 < tau - 1 := by rcases hstrict with h | h; contradiction; linarith
      exact mul_pos (finiteGapCoefficient_pos m hm1 hm8) (sq_pos_of_pos ht)
  exact hp.trans_le hl

theorem finite_scalar_sq_strict (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) (hstrict : m ≤ 3 ∨ 1 < tau) :
    (scalarSectionIntegral m tau) ^ 2 < (Real.pi / 2) ^ 2 * finiteTarget m := by
  rw [scalarSectionIntegral_finite_sq m hm1 hm8 tau htau]
  apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num)))
  exact (div_lt_iff₀ (sq_pos_of_pos (finiteDen_pos m hm1 tau htau))).2
    (sub_pos.mp (finite_polynomial_gap_pos m hm1 hm8 tau htau hstrict))

theorem scalar_small_strict (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarSectionIntegral m tau < pairEndpointValue := by
  have hh := finite_scalar_sq_strict m hm1 (by omega) tau htau (Or.inl hm3)
  rw [finiteTarget_small m hm1 hm3, ← pairEndpointValue_sq] at hh
  exact (sq_lt_sq₀ (scalarSectionIntegral_nonneg m tau) pairEndpointValue_pos.le).1 hh

theorem finite_scalar_large_strict (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) (tau : ℝ) (htau : 1 < tau) :
    scalarSectionIntegral m tau < scalarSectionIntegral m 1 := by
  have hh := finite_scalar_sq_strict m (by omega) hm8 tau htau.le (Or.inr htau)
  rw [← finite_scalar_one_sq m hm4 hm8] at hh
  exact (sq_lt_sq₀ (scalarSectionIntegral_nonneg m tau) (scalarSectionIntegral_nonneg m 1)).1 hh

theorem finite_pair_lt_scalar_one (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) :
    pairEndpointValue < scalarSectionIntegral m 1 := by
  have ht : (1 / 2 : ℝ) < finiteTarget m := by interval_cases m <;> norm_num [finiteTarget]
  have hs : pairEndpointValue ^ 2 < (scalarSectionIntegral m 1) ^ 2 := by
    rw [pairEndpointValue_sq, finite_scalar_one_sq m hm4 hm8]
    exact mul_lt_mul_of_pos_left ht (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num)))
  exact (sq_lt_sq₀ pairEndpointValue_pos.le (scalarSectionIntegral_nonneg m 1)).1 hs

theorem scalar_large_strict (m : ℕ) (hm4 : 4 ≤ m) (tau : ℝ) (htau : 1 < tau) :
    scalarSectionIntegral m tau < scalarSectionIntegral m 1 := by
  by_cases hm8 : m ≤ 8
  · exact finite_scalar_large_strict m hm4 hm8 tau htau
  · exact strictAntiOn_scalarSectionIntegral_large m (by omega) (by simp) htau.le htau

theorem scalar_large_eq_iff (m : ℕ) (hm4 : 4 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarSectionIntegral m tau = scalarSectionIntegral m 1 ↔ tau = 1 := by
  constructor
  · intro heq
    by_contra hne
    exact (ne_of_lt (scalar_large_strict m hm4 tau (lt_of_le_of_ne htau (Ne.symm hne)))) heq
  · intro heq; rw [heq]

theorem pair_lt_scalar_one (m : ℕ) (hm4 : 4 ≤ m) : pairEndpointValue < scalarSectionIntegral m 1 := by
  by_cases hm8 : m ≤ 8
  · exact finite_pair_lt_scalar_one m hm4 hm8
  · have hm9 : 9 ≤ m := by omega
    have hl : pairEndpointValue ≤ scalarSectionIntegral m 2 := by
      rw [← rescaledScalarIntegral_zero m]
      apply le_of_tendsto (rescaledScalarIntegral_tendsto_zero m)
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with tau htau
      rw [← scalarSectionIntegral_rescaling m tau (by linarith)]
      exact (strictAntiOn_scalarSectionIntegral_large m hm9).antitoneOn (by norm_num) ((show (1 : ℝ) ≤ 2 by norm_num).trans htau) htau
    exact hl.trans_lt (strictAntiOn_scalarSectionIntegral_large m hm9 (by norm_num) (by norm_num) (by norm_num))

#print axioms scalar_small_strict
#print axioms scalar_large_eq_iff
#print axioms pair_lt_scalar_one

end SectionProof

