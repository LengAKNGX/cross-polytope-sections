module

public import SectionProof.PairEscapeFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def criticalGapPolynomial (e : ℝ) : ℝ :=
    (27027 / 8 : ℝ) +
    (2316519 / 8 : ℝ) * e +
    (91973313 / 8 : ℝ) * e ^ 2 +
    (574508675169 / 2048 : ℝ) * e ^ 3 +
    (2409821409141 / 512 : ℝ) * e ^ 4 +
    (58960619755605 / 1024 : ℝ) * e ^ 5 +
    (272155301591895 / 512 : ℝ) * e ^ 6 +
    (7747615111003353 / 2048 : ℝ) * e ^ 7 +
    (2692931231964285 / 128 : ℝ) * e ^ 8 +
    (23609212511361219 / 256 : ℝ) * e ^ 9 +
    (41019776731627155 / 128 : ℝ) * e ^ 10 +
    (907567206257448801 / 1024 : ℝ) * e ^ 11 +
    (500985267143612139 / 256 : ℝ) * e ^ 12 +
    (1770625683968591223 / 512 : ℝ) * e ^ 13 +
    (1253717729986324689 / 256 : ℝ) * e ^ 14 +
    (5687661469395241917 / 1024 : ℝ) * e ^ 15 +
    (643558381260070761 / 128 : ℝ) * e ^ 16 +
    (922950864008160363 / 256 : ℝ) * e ^ 17 +
    (258701811974426943 / 128 : ℝ) * e ^ 18 +
    (1775372119074000765 / 2048 : ℝ) * e ^ 19 +
    (140639126151600477 / 512 : ℝ) * e ^ 20 +
    (62043214929870213 / 1024 : ℝ) * e ^ 21 +
    (4252846365292671 / 512 : ℝ) * e ^ 22 +
    (1091349912775437 / 2048 : ℝ) * e ^ 23
noncomputable def criticalDenReverse (e : ℝ) : ℝ :=
    12 +
    612 * e +
    13752 * e ^ 2 +
    179112 * e ^ 3 +
    1497780 * e ^ 4 +
    8427996 * e ^ 5 +
    32602896 * e ^ 6 +
    87364656 * e ^ 7 +
    162026676 * e ^ 8 +
    206155740 * e ^ 9 +
    176057784 * e ^ 10 +
    96289704 * e ^ 11 +
    30454284 * e ^ 12 +
    4235364 * e ^ 13


theorem critical_gap_reversal (tau : ℝ) (htau : 0 < tau) :
    scalarDenominator 6 tau * (finiteN 6 tau) ^ 2 - (1 / 2 : ℝ) * (finiteDen 6 tau) ^ 2 =
      tau ^ 23 * criticalGapPolynomial tau⁻¹ := by
  norm_num [scalarDenominator, finiteN, finiteP, finiteDen, criticalGapPolynomial]
  field_simp [htau.ne']; ring

theorem critical_den_reversal (tau : ℝ) (htau : 0 < tau) :
    finiteDen 6 tau = tau ^ 13 * criticalDenReverse tau⁻¹ := by
  norm_num [finiteDen, criticalDenReverse]
  field_simp [htau.ne']; ring

theorem critical_rational_gap_identity (tau : ℝ) (htau : 1 ≤ tau) :
    tau ^ 3 * (scalarDenominator 6 tau * (finiteN 6 tau) ^ 2 / (finiteDen 6 tau) ^ 2 - (1 / 2 : ℝ)) =
      criticalGapPolynomial tau⁻¹ / (criticalDenReverse tau⁻¹) ^ 2 := by
  have ht : 0 < tau := by linarith
  have hd : 0 < finiteDen 6 tau := finiteDen_pos 6 (by norm_num) tau htau
  have hrd : 0 < criticalDenReverse tau⁻¹ := by unfold criticalDenReverse; positivity
  calc
    _ = tau ^ 3 * (scalarDenominator 6 tau * (finiteN 6 tau) ^ 2 -
        (1 / 2 : ℝ) * (finiteDen 6 tau) ^ 2) / (finiteDen 6 tau) ^ 2 := by field_simp
    _ = tau ^ 3 * (tau ^ 23 * criticalGapPolynomial tau⁻¹) /
        (tau ^ 13 * criticalDenReverse tau⁻¹) ^ 2 := by rw [critical_gap_reversal tau ht, critical_den_reversal tau ht]
    _ = _ := by field_simp

theorem critical_squared_gap_identity (tau : ℝ) (htau : 1 ≤ tau) :
    tau ^ 3 * ((scalarSectionIntegral 6 tau) ^ 2 - pairEndpointValue ^ 2) =
      (Real.pi / 2) ^ 2 * criticalGapPolynomial tau⁻¹ / (criticalDenReverse tau⁻¹) ^ 2 := by
  rw [scalarSectionIntegral_finite_sq 6 (by norm_num) (by norm_num) tau htau, pairEndpointValue_sq]
  calc
    _ = (Real.pi / 2) ^ 2 * (tau ^ 3 * (scalarDenominator 6 tau * (finiteN 6 tau) ^ 2 /
        (finiteDen 6 tau) ^ 2 - (1 / 2 : ℝ))) := by ring
    _ = _ := by rw [critical_rational_gap_identity tau htau]; ring

theorem critical_squared_gap_tendsto :
    Tendsto (fun tau : ℝ => tau ^ 3 * ((scalarSectionIntegral 6 tau) ^ 2 - pairEndpointValue ^ 2)) atTop
      (𝓝 ((Real.pi / 2) ^ 2 * (3003 / 128 : ℝ))) := by
  have hi : Tendsto (fun tau : ℝ => tau⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, id_eq] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id
  have hc : ContinuousAt (fun e : ℝ => (Real.pi / 2) ^ 2 * criticalGapPolynomial e / (criticalDenReverse e) ^ 2) 0 := by
    unfold criticalGapPolynomial criticalDenReverse
    fun_prop (disch := norm_num)
  have hh := hc.tendsto.comp hi
  have hv : (Real.pi / 2) ^ 2 * criticalGapPolynomial 0 / (criticalDenReverse 0) ^ 2 =
      (Real.pi / 2) ^ 2 * (3003 / 128 : ℝ) := by norm_num [criticalGapPolynomial, criticalDenReverse]; ring
  rw [hv] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with tau htau
  exact (critical_squared_gap_identity tau htau).symm

/-- Sharp cubic escape at the degenerate pair configuration in dimension eight. -/
theorem critical_cubic_escape_limit :
    Tendsto (fun tau : ℝ => tau ^ 3 * (scalarSectionIntegral 6 tau - pairEndpointValue)) atTop
      (𝓝 ((3003 / 128 : ℝ) * pairEndpointValue)) := by
  have hp := scalarSectionIntegral_tendsto_pair 6
  have hd : pairEndpointValue + pairEndpointValue ≠ 0 := (add_pos pairEndpointValue_pos pairEndpointValue_pos).ne'
  have hh := critical_squared_gap_tendsto.div (hp.add_const pairEndpointValue) hd
  have hv : ((Real.pi / 2) ^ 2 * (3003 / 128 : ℝ)) / (pairEndpointValue + pairEndpointValue) =
      (3003 / 128 : ℝ) * pairEndpointValue := by
    field_simp [pairEndpointValue_pos.ne']
    nlinarith [pairEndpointValue_sq]
  rw [hv] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with tau htau
  have hden : 0 < scalarSectionIntegral 6 tau + pairEndpointValue :=
    add_pos_of_nonneg_of_pos (scalarSectionIntegral_nonneg 6 tau) pairEndpointValue_pos
  change (tau ^ 3 * ((scalarSectionIntegral 6 tau) ^ 2 - pairEndpointValue ^ 2)) /
    (scalarSectionIntegral 6 tau + pairEndpointValue) = tau ^ 3 * (scalarSectionIntegral 6 tau - pairEndpointValue)
  field_simp [hden.ne'] <;> ring

theorem critical_cubic_escape_constant_pos : 0 < (3003 / 128 : ℝ) * pairEndpointValue :=
  mul_pos (by norm_num) pairEndpointValue_pos

#print axioms critical_cubic_escape_limit

end SectionProof

