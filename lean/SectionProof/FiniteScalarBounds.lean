module

public import SectionProof.FiniteScalarCertificates

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def pairEndpointValue : ℝ := Real.sqrt 2 * (Real.pi / 4)

theorem rescaledScalarIntegral_zero (m : ℕ) : rescaledScalarIntegral m 0 = pairEndpointValue := by
  have he : rescaledScalarIntegral m 0 = Real.sqrt 2 * baseMoment 2 := by
    norm_num [rescaledScalarIntegral, rescaledDenominator, rescaledScalarKernel, baseMoment, pow_two]
  rw [he, baseMoment_closed 2 (by norm_num)]
  norm_num [baseRatio, pairEndpointValue]
  ring

theorem pairEndpointValue_pos : 0 < pairEndpointValue := by
  unfold pairEndpointValue
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (div_pos Real.pi_pos (by norm_num))

theorem pairEndpointValue_sq : pairEndpointValue ^ 2 = (Real.pi / 2) ^ 2 * (1 / 2 : ℝ) := by
  unfold pairEndpointValue
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem twoCoordinate_integral_value (n : ℕ) (hn : 2 ≤ n) :
    sectionIntegral (twoCoordinate n) = pairEndpointValue := by
  rw [twoCoordinate_integral_rescaled n 0 hn, rescaledScalarIntegral_zero]

theorem scalarSectionIntegral_nonneg (m : ℕ) (tau : ℝ) : 0 ≤ scalarSectionIntegral m tau := by
  change 0 ≤ Real.sqrt (scalarDenominator m tau) * (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t)
  exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun t => (rawScalarKernel_pos m tau t).le))

theorem finite_scalar_sq_bound (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (tau : ℝ) (htau : 1 ≤ tau) :
    (scalarSectionIntegral m tau) ^ 2 ≤ (Real.pi / 2) ^ 2 * finiteTarget m := by
  rw [scalarSectionIntegral_finite_sq m hm1 hm8 tau htau]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (div_le_iff₀ (sq_pos_of_pos (finiteDen_pos m hm1 tau htau))).2 (finite_polynomial_bound m hm1 hm8 tau htau)

theorem finite_scalar_one_sq (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) :
    (scalarSectionIntegral m 1) ^ 2 = (Real.pi / 2) ^ 2 * finiteTarget m := by
  rw [scalarSectionIntegral_finite_sq m (by omega) hm8 1 (by norm_num), finiteTarget_at_one m hm4 hm8]
  have hd : finiteDen m 1 ≠ 0 := (finiteDen_pos m (by omega) 1 (by norm_num)).ne'
  field_simp

theorem finite_scalar_small_bound (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarSectionIntegral m tau ≤ pairEndpointValue := by
  have hh := finite_scalar_sq_bound m hm1 (by omega) tau htau
  rw [finiteTarget_small m hm1 hm3, ← pairEndpointValue_sq] at hh
  exact (sq_le_sq₀ (scalarSectionIntegral_nonneg m tau) pairEndpointValue_pos.le).1 hh

theorem finite_scalar_large_bound (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarSectionIntegral m tau ≤ scalarSectionIntegral m 1 := by
  have hh := finite_scalar_sq_bound m (by omega) hm8 tau htau
  rw [← finite_scalar_one_sq m hm4 hm8] at hh
  exact (sq_le_sq₀ (scalarSectionIntegral_nonneg m tau) (scalarSectionIntegral_nonneg m 1)).1 hh

theorem finite_pair_le_scalar_one (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) :
    pairEndpointValue ≤ scalarSectionIntegral m 1 := by
  have hs : pairEndpointValue ^ 2 ≤ (scalarSectionIntegral m 1) ^ 2 := by
    rw [pairEndpointValue_sq, finite_scalar_one_sq m hm4 hm8]
    exact mul_le_mul_of_nonneg_left (finiteTarget_pair_le m hm4 hm8) (sq_nonneg _)
  exact (sq_le_sq₀ pairEndpointValue_pos.le (scalarSectionIntegral_nonneg m 1)).1 hs

/-- The original maximization assertion in all remaining finite dimensions 3 through 10. -/
theorem sectionMaximum_finite_dimension (n : ℕ) (hn3 : 3 ≤ n) (hn10 : n ≤ 10)
    (a : Fin n → ℝ) (ha : Admissible a) :
    sectionIntegral a ≤ sectionIntegral (if n < 6 then twoCoordinate n else oneLarge n) := by
  have hn2 : 2 ≤ n := by omega
  have hm1 : 1 ≤ n - 2 := by omega
  have hm8 : n - 2 ≤ 8 := by omega
  by_cases hsmall : n < 6
  · rw [ite_eq_left hsmall]
    apply sectionIntegral_bound_of_scalar_bounds n hn2 _ le_rfl ?_ a ha
    intro tau htau
    rw [twoCoordinate_integral_value n hn2]
    exact finite_scalar_small_bound (n - 2) hm1 (by omega) tau htau
  · rw [ite_eq_right hsmall]
    apply sectionIntegral_bound_of_scalar_bounds n hn2 _ ?_ ?_ a ha
    · rw [twoCoordinate_integral_value n hn2, oneLarge_integral_scalar_one n hn2]
      exact finite_pair_le_scalar_one (n - 2) (by omega) hm8
    · intro tau htau
      rw [oneLarge_integral_scalar_one n hn2]
      exact finite_scalar_large_bound (n - 2) (by omega) hm8 tau htau

#print axioms finite_scalar_small_bound
#print axioms finite_scalar_large_bound
#print axioms sectionMaximum_finite_dimension

end SectionProof
