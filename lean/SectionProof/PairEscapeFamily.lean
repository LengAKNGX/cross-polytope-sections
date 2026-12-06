module

public import SectionProof.QualitativeStability

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem above_pair_certificate_6 (z : ℝ) (hz : 0 ≤ z) :
    0 < scalarDenominator 6 (1 + z) * (finiteN 6 (1 + z)) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen 6 (1 + z)) ^ 2 := by
  have he : scalarDenominator 6 (1 + z) * (finiteN 6 (1 + z)) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen 6 (1 + z)) ^ 2 =
        29056500624978144 +
        232452004999825152 * z +
        875670235404247656 * z ^ 2 +
        2064655400509037232 * z ^ 3 +
        3416158081615511016 * z ^ 4 +
        4215510201235335696 * z ^ 5 +
        4025237967425274768 * z ^ 6 +
        3046028256319089420 * z ^ 7 +
        1856162583052012548 * z ^ 8 +
        920646380214674406 * z ^ 9 +
        (748541808646469973 / 2 : ℝ) * z ^ 10 +
        (1001744879635494783 / 8 : ℝ) * z ^ 11 +
        (138146133037821633 / 4 : ℝ) * z ^ 12 +
        (15698992118056137 / 2 : ℝ) * z ^ 13 +
        (46926236109436821 / 32 : ℝ) * z ^ 14 +
        (3585751527961413 / 16 : ℝ) * z ^ 15 +
        (3559072005379197 / 128 : ℝ) * z ^ 16 +
        (177240448371087 / 64 : ℝ) * z ^ 17 +
        (111527552277081 / 512 : ℝ) * z ^ 18 +
        (3381059482893 / 256 : ℝ) * z ^ 19 +
        (1218200266593 / 2048 : ℝ) * z ^ 20 +
        (74887281 / 4 : ℝ) * z ^ 21 +
        (734535 / 2 : ℝ) * z ^ 22 +
        (27027 / 8 : ℝ) * z ^ 23 := by
    norm_num [finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  positivity

theorem above_pair_certificate_7 (z : ℝ) (hz : 0 ≤ z) :
    0 < scalarDenominator 7 (1 + z) * (finiteN 7 (1 + z)) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen 7 (1 + z)) ^ 2 := by
  have he : scalarDenominator 7 (1 + z) * (finiteN 7 (1 + z)) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen 7 (1 + z)) ^ 2 =
        (2783081833844752038753 / 32 : ℝ) +
        (25047736504602768348777 / 32 : ℝ) * z +
        (6850271985047962559596165 / 2048 : ℝ) * z ^ 2 +
        (73955992867198223576583929 / 8192 : ℝ) * z ^ 3 +
        (141480818748211626085204817 / 8192 : ℝ) * z ^ 4 +
        (102043221317002212201442509 / 4096 : ℝ) * z ^ 5 +
        (57644545780145490764061499 / 2048 : ℝ) * z ^ 6 +
        (836928018038993866292533219 / 32768 : ℝ) * z ^ 7 +
        (310332228818414574661509347 / 16384 : ℝ) * z ^ 8 +
        (380831696387958668550304579 / 32768 : ℝ) * z ^ 9 +
        (780168224608743436385736019 / 131072 : ℝ) * z ^ 10 +
        (1342289489550084538289206737 / 524288 : ℝ) * z ^ 11 +
        (486928207412095512710545815 / 524288 : ℝ) * z ^ 12 +
        (149357562028847450748448475 / 524288 : ℝ) * z ^ 13 +
        (38785400298759627032142469 / 524288 : ℝ) * z ^ 14 +
        (4263493934045279998512861 / 262144 : ℝ) * z ^ 15 +
        (792642231554391180747197 / 262144 : ℝ) * z ^ 16 +
        (124319332481449061631283 / 262144 : ℝ) * z ^ 17 +
        (16387671290496257168123 / 262144 : ℝ) * z ^ 18 +
        (3611546058273032119093 / 524288 : ℝ) * z ^ 19 +
        (330181249048117406779 / 524288 : ℝ) * z ^ 20 +
        (24790149478842875071 / 524288 : ℝ) * z ^ 21 +
        (1507259194468148681 / 524288 : ℝ) * z ^ 22 +
        (2274457696978481 / 16384 : ℝ) * z ^ 23 +
        (678686639154209 / 131072 : ℝ) * z ^ 24 +
        (36636182261 / 256 : ℝ) * z ^ 25 +
        (701655549 / 256 : ℝ) * z ^ 26 +
        (4116343 / 128 : ℝ) * z ^ 27 +
        (343 / 2 : ℝ) * z ^ 28 := by
    norm_num [finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  positivity

theorem above_pair_certificate_8 (z : ℝ) (hz : 0 ≤ z) :
    0 < scalarDenominator 8 (1 + z) * (finiteN 8 (1 + z)) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen 8 (1 + z)) ^ 2 := by
  have he : scalarDenominator 8 (1 + z) * (finiteN 8 (1 + z)) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen 8 (1 + z)) ^ 2 =
        297208586575202419509760 +
        2972085865752024195097600 * z +
        14193916027926861664332288 * z ^ 2 +
        43085684662917800063067136 * z ^ 3 +
        93339877145325571403233280 * z ^ 4 +
        153618321560410332923657472 * z ^ 5 +
        199638653280496646528292608 * z ^ 6 +
        210235584320485777132027744 * z ^ 7 +
        182694310436872526564520276 * z ^ 8 +
        132746908555188352931899552 * z ^ 9 +
        81437476542484991833370460 * z ^ 10 +
        42486878304653068830044714 * z ^ 11 +
        (37901403044157605852190679 / 2 : ℝ) * z ^ 12 +
        (14508948905973224483648367 / 2 : ℝ) * z ^ 13 +
        2389755933936307885342795 * z ^ 14 +
        (5428603437689021952458915 / 8 : ℝ) * z ^ 15 +
        (21277019156499167608581573 / 128 : ℝ) * z ^ 16 +
        (2248368145832622139092247 / 64 : ℝ) * z ^ 17 +
        (819351893907088108957141 / 128 : ℝ) * z ^ 18 +
        (128528506544675101142773 / 128 : ℝ) * z ^ 19 +
        (69270618569449629230919 / 512 : ℝ) * z ^ 20 +
        (7990644748482581441327 / 512 : ℝ) * z ^ 21 +
        (196413001233364575269 / 128 : ℝ) * z ^ 22 +
        (130905628053662779611 / 1024 : ℝ) * z ^ 23 +
        (73350875416998018517 / 8192 : ℝ) * z ^ 24 +
        (1068734390975253799 / 2048 : ℝ) * z ^ 25 +
        (102229641115122005 / 4096 : ℝ) * z ^ 26 +
        (1968591401190603 / 2048 : ℝ) * z ^ 27 +
        (237765948536289 / 8192 : ℝ) * z ^ 28 +
        (2641506307 / 4 : ℝ) * z ^ 29 +
        (42491019 / 4 : ℝ) * z ^ 30 +
        (429681 / 4 : ℝ) * z ^ 31 +
        512 * z ^ 32 := by
    norm_num [finiteDen, finiteN, finiteP, scalarDenominator]
    ring
  rw [he]
  positivity

theorem finite_scalar_above_pair (m : ℕ) (hm6 : 6 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) : pairEndpointValue < scalarSectionIntegral m tau := by
  have hp : 0 < scalarDenominator m tau * (finiteN m tau) ^ 2 -
      (1 / 2 : ℝ) * (finiteDen m tau) ^ 2 := by
    have heq : tau = 1 + (tau - 1) := by ring
    rw [heq]
    interval_cases m
    · exact above_pair_certificate_6 (tau - 1) (by linarith)
    · exact above_pair_certificate_7 (tau - 1) (by linarith)
    · exact above_pair_certificate_8 (tau - 1) (by linarith)
  have hratio : (1 / 2 : ℝ) < scalarDenominator m tau * (finiteN m tau) ^ 2 / (finiteDen m tau) ^ 2 :=
    (lt_div_iff₀ (sq_pos_of_pos (finiteDen_pos m (by omega) tau htau))).2 (sub_pos.mp hp)
  have hsq : pairEndpointValue ^ 2 < (scalarSectionIntegral m tau) ^ 2 := by
    rw [pairEndpointValue_sq, scalarSectionIntegral_finite_sq m (by omega) hm8 tau htau]
    exact mul_lt_mul_of_pos_left hratio (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num)))
  exact (sq_lt_sq₀ pairEndpointValue_pos.le (scalarSectionIntegral_nonneg m tau)).1 hsq

/-- Every point of this family lies strictly above the pair endpoint once n=m+2>=8. -/
theorem scalar_above_pair (m : ℕ) (hm6 : 6 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    pairEndpointValue < scalarSectionIntegral m tau := by
  by_cases hm8 : m ≤ 8
  · exact finite_scalar_above_pair m hm6 hm8 tau htau
  · have hm9 : 9 ≤ m := by omega
    have hlow : pairEndpointValue ≤ scalarSectionIntegral m (tau + 1) := by
      rw [← rescaledScalarIntegral_zero m]
      apply le_of_tendsto (rescaledScalarIntegral_tendsto_zero m)
      filter_upwards [eventually_ge_atTop (tau + 1)] with s hs
      rw [← scalarSectionIntegral_rescaling m s (by linarith)]
      exact (strictAntiOn_scalarSectionIntegral_large m hm9).antitoneOn
        (show 1 ≤ tau + 1 by linarith) (show 1 ≤ s by linarith) hs
    exact hlow.trans_lt (strictAntiOn_scalarSectionIntegral_large m hm9 htau (show 1 ≤ tau + 1 by linarith) (show tau < tau + 1 by linarith))

theorem scalarSectionIntegral_tendsto_pair (m : ℕ) :
    Tendsto (scalarSectionIntegral m) atTop (𝓝 pairEndpointValue) := by
  have hh := rescaledScalarIntegral_tendsto_zero m
  rw [rescaledScalarIntegral_zero m] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with tau htau
  exact (scalarSectionIntegral_rescaling m tau (by linarith)).symm

#print axioms scalar_above_pair
#print axioms scalarSectionIntegral_tendsto_pair

end SectionProof

