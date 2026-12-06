module

public import SectionProof.ScalarDerivativeIdentity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem integral_scalarTargetIntegrand_neg (m : ℕ) (hm : 9 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    (∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m tau t) < 0 := by
  have hb : 1 ≤ tau + (m : ℝ) := by have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h0 : IntegrableOn (derivativeDensity m (tau + (m : ℝ)) tau) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 0 (Or.inl rfl)
  have h2 : IntegrableOn (fun t => t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 1 (Or.inr rfl)
  have hmoment := actual_large_dimension_moment_target m hm tau htau
  unfold derivativeScaledMoment at hmoment
  rw [← mul_div_assoc] at hmoment
  have hh := (div_lt_iff₀ (integral_derivativeDensity_pos m _ tau hb htau)).1 hmoment
  have he : scalarTargetIntegrand m tau = fun t =>
      (tau * (tau + (m : ℝ))) * (t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) -
        ((m : ℝ) - 1) * derivativeDensity m (tau + (m : ℝ)) tau t := by
    ext t; unfold scalarTargetIntegrand; ring
  rw [he, integral_sub (h2.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul]
  linarith

theorem scalarSectionIntegral_deriv_neg (m : ℕ) (hm : 9 ≤ m) (tau : ℝ) (htau : 1 < tau) :
    deriv (scalarSectionIntegral m) tau < 0 := by
  have hm1 : 1 ≤ m := by omega
  rw [(hasDerivAt_scalarSectionIntegral_factored m hm1 tau htau.le).deriv]
  have hP : 0 < scalarPrefactor m tau := by
    have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have ht : 0 < tau := by linarith
    have htm : 0 < tau - 1 := by linarith
    unfold scalarPrefactor
    positivity
  exact mul_neg_of_pos_of_neg (div_pos hP (Real.sqrt_pos.2 (scalarDenominator_pos m hm1 tau)))
    (integral_scalarTargetIntegrand_neg m hm tau htau.le)

/-- The concrete single-parameter integral is strictly decreasing for every m>=9. -/
theorem strictAntiOn_scalarSectionIntegral_large (m : ℕ) (hm : 9 ≤ m) :
    StrictAntiOn (scalarSectionIntegral m) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · intro tau htau
    exact (hasDerivAt_scalarSectionIntegral_raw m (by omega) tau htau).continuousAt.continuousWithinAt
  · intro tau htau
    rw [interior_Ici] at htau
    exact scalarSectionIntegral_deriv_neg m hm tau htau

theorem scalarSectionIntegral_large_bound (m : ℕ) (hm : 9 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarSectionIntegral m tau ≤ scalarSectionIntegral m 1 :=
  (strictAntiOn_scalarSectionIntegral_large m hm).antitoneOn (by simp) htau htau

#print axioms scalarSectionIntegral_deriv_neg
#print axioms strictAntiOn_scalarSectionIntegral_large
#print axioms scalarSectionIntegral_large_bound

end SectionProof
