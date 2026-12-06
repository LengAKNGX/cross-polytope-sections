module

public import SectionProof.LargeDimensionMonotonicity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def rescaledScalarKernel (m : ℕ) (e t : ℝ) : ℝ :=
  (1 + (1 + (m : ℝ) * e) ^ 2 * t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ * ((1 + e ^ 2 * t ^ 2)⁻¹) ^ m
noncomputable def rescaledDenominator (m : ℕ) (e : ℝ) : ℝ := (1 + (m : ℝ) * e) ^ 2 + 1 + (m : ℝ) * e ^ 2
noncomputable def rescaledScalarIntegral (m : ℕ) (e : ℝ) : ℝ :=
  Real.sqrt (rescaledDenominator m e) * (∫ t in Ioi (0 : ℝ), rescaledScalarKernel m e t)

theorem rescaledScalarKernel_pos (m : ℕ) (e t : ℝ) : 0 < rescaledScalarKernel m e t := by
  unfold rescaledScalarKernel; positivity

theorem rescaledScalarKernel_bound (m : ℕ) (e t : ℝ) : rescaledScalarKernel m e t ≤ (1 + t ^ 2)⁻¹ := by
  have hA : (1 + (1 + (m : ℝ) * e) ^ 2 * t ^ 2)⁻¹ ≤ (1 : ℝ) :=
    (inv_le_one₀ (by positivity)).2 (by nlinarith [mul_nonneg (sq_nonneg (1 + (m : ℝ) * e)) (sq_nonneg t)])
  have hB : ((1 + e ^ 2 * t ^ 2)⁻¹) ^ m ≤ (1 : ℝ) := pow_le_one₀ (by positivity)
    ((inv_le_one₀ (by positivity)).2 (by nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg t)]))
  have hh : (1 + (1 + (m : ℝ) * e) ^ 2 * t ^ 2)⁻¹ * ((1 + e ^ 2 * t ^ 2)⁻¹) ^ m ≤ (1 : ℝ) := by
    simpa using mul_le_mul hA hB (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  unfold rescaledScalarKernel
  calc
    _ = ((1 + (1 + (m : ℝ) * e) ^ 2 * t ^ 2)⁻¹ * ((1 + e ^ 2 * t ^ 2)⁻¹) ^ m) * (1 + t ^ 2)⁻¹ := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hh

theorem continuous_rescaledScalarIntegral (m : ℕ) : Continuous (rescaledScalarIntegral m) := by
  have hc : Continuous (fun e : ℝ => ∫ t in Ioi (0 : ℝ), rescaledScalarKernel m e t) := by
    apply continuous_of_dominated (bound := fun t : ℝ => (1 + t ^ 2)⁻¹)
    · intro e
      have hh : Continuous (rescaledScalarKernel m e) := by
        unfold rescaledScalarKernel; fun_prop (disch := intros; positivity)
      exact hh.aestronglyMeasurable
    · intro e
      apply Filter.Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs, abs_of_pos (rescaledScalarKernel_pos m e t)]
      exact rescaledScalarKernel_bound m e t
    · exact integrable_inv_one_add_sq.integrableOn
    · apply Filter.Eventually.of_forall
      intro t
      unfold rescaledScalarKernel
      fun_prop (disch := intros; positivity)
  exact (by unfold rescaledDenominator; fun_prop : Continuous (fun e => Real.sqrt (rescaledDenominator m e))).mul hc

theorem rawScalarKernel_rescaling (m : ℕ) (tau : ℝ) (htau : 0 < tau) (t : ℝ) :
    rawScalarKernel m tau t = rescaledScalarKernel m tau⁻¹ (tau * t) := by
  have h1 : 1 + (1 + (m : ℝ) * tau⁻¹) ^ 2 * (tau * t) ^ 2 =
      1 + (tau + (m : ℝ)) ^ 2 * t ^ 2 := by field_simp
  have h2 : 1 + tau⁻¹ ^ 2 * (tau * t) ^ 2 = 1 + t ^ 2 := by field_simp
  unfold rawScalarKernel rescaledScalarKernel
  rw [h1, h2, mul_pow]

theorem scalarSectionIntegral_rescaling (m : ℕ) (tau : ℝ) (htau : 0 < tau) :
    scalarSectionIntegral m tau = rescaledScalarIntegral m tau⁻¹ := by
  have hD : scalarDenominator m tau = tau ^ 2 * rescaledDenominator m tau⁻¹ := by
    unfold scalarDenominator rescaledDenominator
    field_simp
  have hroot : Real.sqrt (scalarDenominator m tau) = tau * Real.sqrt (rescaledDenominator m tau⁻¹) := by
    rw [hD, Real.sqrt_mul (sq_nonneg tau), Real.sqrt_sq_eq_abs, abs_of_pos htau]
  change Real.sqrt (scalarDenominator m tau) * (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t) = _
  simp_rw [rawScalarKernel_rescaling m tau htau]
  rw [integral_comp_mul_left_Ioi (rescaledScalarKernel m tau⁻¹) 0 htau]
  simp only [mul_zero, smul_eq_mul]
  rw [hroot]
  unfold rescaledScalarIntegral
  field_simp

theorem rescaledScalarIntegral_tendsto_zero (m : ℕ) :
    Tendsto (fun tau : ℝ => rescaledScalarIntegral m tau⁻¹) atTop (𝓝 (rescaledScalarIntegral m 0)) := by
  have hi : Tendsto (fun tau : ℝ => tau⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, id_eq] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id
  exact (continuous_rescaledScalarIntegral m).continuousAt.tendsto.comp hi

theorem pair_limit_le_scalar_one (m : ℕ) (hm : 9 ≤ m) :
    rescaledScalarIntegral m 0 ≤ scalarSectionIntegral m 1 := by
  apply le_of_tendsto (rescaledScalarIntegral_tendsto_zero m)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with tau htau
  rw [← scalarSectionIntegral_rescaling m tau (by linarith)]
  exact scalarSectionIntegral_large_bound m hm tau htau

#print axioms continuous_rescaledScalarIntegral
#print axioms scalarSectionIntegral_rescaling
#print axioms pair_limit_le_scalar_one

end SectionProof

