module

public import SectionProof.ScalarEndpoint

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem twoCoordinate_kernel (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    sectionKernel (twoCoordinate n) t = (1 + (1 / 2 : ℝ) * t ^ 2)⁻¹ ^ 2 := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j ≠ k := by intro h; have hh := congrArg Fin.val h; simp [j, k] at hh
  have hc : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hj : (twoCoordinate n j) ^ 2 = 1 / 2 := by simp [twoCoordinate, j, hc]
  have hk : (twoCoordinate n k) ^ 2 = 1 / 2 := by simp [twoCoordinate, k, hc]
  have hr : ∀ i, i ≠ j → i ≠ k → twoCoordinate n i = 0 := by
    intro i hij hik
    have h0 : i.val ≠ 0 := by intro h; exact hij (Fin.ext h)
    have h1 : i.val ≠ 1 := by intro h; exact hik (Fin.ext h)
    simp [twoCoordinate, h0, h1]
  exact sectionKernel_two_support _ j k hjk hj hk hr t

theorem twoCoordinate_integral_rescaled (n m : ℕ) (hn : 2 ≤ n) :
    sectionIntegral (twoCoordinate n) = rescaledScalarIntegral m 0 := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have he : (fun t => sectionKernel (twoCoordinate n) t) = fun t => ((1 + (c * t) ^ 2)⁻¹) ^ 2 := by
    ext t; rw [twoCoordinate_kernel n hn, mul_pow, hc2]
  change (∫ t in Ioi (0 : ℝ), sectionKernel (twoCoordinate n) t) = _
  rw [he, integral_comp_mul_left_Ioi (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) 0 hc]
  simp only [mul_zero, smul_eq_mul]
  dsimp [c]
  norm_num [rescaledScalarIntegral, rescaledDenominator, rescaledScalarKernel, pow_two]

theorem oneLarge_singleParameter (n : ℕ) (hn : 2 ≤ n) :
    ∃ j k : Fin n, j ≠ k ∧ singleParameterVector n j k 1 = oneLarge n := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨n - 1, by omega⟩
  have hjk : j ≠ k := by intro h; have hh := congrArg Fin.val h; dsimp [j, k] at hh; omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hP : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnpos hnm
  have hD : normalDenominator n 1 = (n : ℝ) * ((n : ℝ) - 1) := by unfold normalDenominator; ring
  have hnegative : Real.sqrt (((n : ℝ) - 1) / n) =
      ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hsq : (((n : ℝ) - 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 = ((n : ℝ) - 1) / n := by
      rw [div_pow, Real.sq_sqrt hP.le]
      field_simp
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (div_pos hnm (Real.sqrt_pos.2 hP)).le]
  refine ⟨j, k, hjk, ?_⟩
  funext i
  have hindex : i.val + 1 = n ↔ i = k := by
    constructor
    · intro hi; apply Fin.ext; change i.val = n - 1; omega
    · intro hi; subst i; dsimp [k]; omega
  by_cases hik : i = k
  · have hlast := hindex.mpr hik
    simp only [singleParameterVector, ite_eq_left hik, hD, oneLarge, ite_eq_left hlast, hnegative]
    ring
  · have hlast : ¬i.val + 1 = n := fun h => hik (hindex.mp h)
    simp only [singleParameterVector, ite_eq_right hik, hD, oneLarge, ite_eq_right hlast, ite_self, one_div]

theorem oneLarge_integral_scalar_one (n : ℕ) (hn : 2 ≤ n) :
    sectionIntegral (oneLarge n) = scalarSectionIntegral (n - 2) 1 := by
  obtain ⟨j, k, hjk, heq⟩ := oneLarge_singleParameter n hn
  rw [← heq]
  exact singleParameterVector_integral hn j k hjk 1 (by norm_num)

/-- The original maximization assertion in every dimension n>=11. -/
theorem sectionMaximum_large_dimension (n : ℕ) (hn : 11 ≤ n) (a : Fin n → ℝ) (ha : Admissible a) :
    sectionIntegral a ≤ sectionIntegral (oneLarge n) := by
  have hn2 : 2 ≤ n := by omega
  have hm : 9 ≤ n - 2 := by omega
  apply sectionIntegral_bound_of_scalar_bounds n hn2 (sectionIntegral (oneLarge n)) ?_ ?_ a ha
  · rw [twoCoordinate_integral_rescaled n (n - 2) hn2, oneLarge_integral_scalar_one n hn2]
    exact pair_limit_le_scalar_one (n - 2) hm
  · intro tau htau
    rw [oneLarge_integral_scalar_one n hn2]
    exact scalarSectionIntegral_large_bound (n - 2) hm tau htau

#print axioms twoCoordinate_integral_rescaled
#print axioms oneLarge_integral_scalar_one
#print axioms sectionMaximum_large_dimension

end SectionProof

