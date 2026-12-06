module

public import SectionProof.ReducedStability

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

/-- A dimension-independent parameter neighborhood with a strictly negative moment target. -/
theorem actual_regular_neighborhood_moment_target (m : ℕ) (hm : 4 ≤ m)
    (tau : ℝ) (htau : 1 ≤ tau) (htauU : tau ≤ 5 / 4) :
    derivativeScaledMoment m tau < (m : ℝ) - 1 := by
  have hmr : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hden : 0 < 2 * (m : ℝ) + 3 := by positivity
  have hq : tau * (tau + (m : ℝ)) ≤ (5 / 4 : ℝ) * (5 / 4 + (m : ℝ)) := by
    nlinarith [mul_nonneg (show 0 ≤ 5 / 4 - tau by linarith) (show 0 ≤ tau + (m : ℝ) by linarith)]
  have hpoly : 5 * ((5 / 4 : ℝ) * (5 / 4 + (m : ℝ))) < ((m : ℝ) - 1) * (2 * (m : ℝ) + 3) := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 4 by linarith) hm0]
  have hb : 5 * (tau * (tau + (m : ℝ))) / (2 * (m : ℝ) + 3) < (m : ℝ) - 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  exact (actual_two_moment_bounds m tau htau).1.trans_lt hb

theorem integral_scalarTargetIntegrand_regular_neg (m : ℕ) (hm : 4 ≤ m)
    (tau : ℝ) (htau : 1 ≤ tau) (htauU : tau ≤ 5 / 4) :
    (∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m tau t) < 0 := by
  have hb : 1 ≤ tau + (m : ℝ) := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h0 : IntegrableOn (derivativeDensity m (tau + (m : ℝ)) tau) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 0 (Or.inl rfl)
  have h2 : IntegrableOn (fun t => t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 1 (Or.inr rfl)
  have hmoment := actual_regular_neighborhood_moment_target m hm tau htau htauU
  unfold derivativeScaledMoment at hmoment
  rw [← mul_div_assoc] at hmoment
  have hh := (div_lt_iff₀ (integral_derivativeDensity_pos m _ tau hb htau)).1 hmoment
  have he : scalarTargetIntegrand m tau = fun t =>
      (tau * (tau + (m : ℝ))) * (t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) -
        ((m : ℝ) - 1) * derivativeDensity m (tau + (m : ℝ)) tau t := by
    ext t; unfold scalarTargetIntegrand; ring
  rw [he, integral_sub (h2.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul]
  linarith

/-- The moment needed for a strictly negative regular constrained Hessian is negative in every n>=6. -/
theorem integral_scalarTargetIntegrand_at_regular_neg (m : ℕ) (hm : 4 ≤ m) :
    (∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m 1 t) < 0 :=
  integral_scalarTargetIntegrand_regular_neg m hm 1 (by norm_num) (by norm_num)

theorem scalarSectionIntegral_deriv_regular_neg (m : ℕ) (hm : 4 ≤ m)
    (tau : ℝ) (htau : 1 < tau) (htauU : tau ≤ 5 / 4) :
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
    (integral_scalarTargetIntegrand_regular_neg m hm tau htau.le htauU)

theorem strictAntiOn_scalarSectionIntegral_regular (m : ℕ) (hm : 4 ≤ m) :
    StrictAntiOn (scalarSectionIntegral m) (Icc 1 (5 / 4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 1 (5 / 4))
  · intro tau htau
    exact (hasDerivAt_scalarSectionIntegral_raw m (by omega) tau htau.1).continuousAt.continuousWithinAt
  · intro tau htau
    rw [interior_Icc] at htau
    exact scalarSectionIntegral_deriv_regular_neg m hm tau htau.1 htau.2.le

#print axioms integral_scalarTargetIntegrand_at_regular_neg
#print axioms strictAntiOn_scalarSectionIntegral_regular

end SectionProof