module

public import SectionProof.CriticalCubic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def reducedQuadraticConstant (m : ℕ) : ℝ :=
  (Real.pi / 2) ^ 2 * finiteGapCoefficient m /
    (2 * scalarSectionIntegral m 1 * (finiteDen m 2) ^ 2)

theorem reducedQuadraticConstant_pos (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8) :
    0 < reducedQuadraticConstant m := by
  have hS : 0 < scalarSectionIntegral m 1 := pairEndpointValue_pos.trans (pair_lt_scalar_one m hm4)
  unfold reducedQuadraticConstant
  exact div_pos (mul_pos (sq_pos_of_pos (div_pos Real.pi_pos (by norm_num)))
    (finiteGapCoefficient_pos m (by omega) hm8))
    (mul_pos (mul_pos (by norm_num) hS) (sq_pos_of_pos (finiteDen_pos m (by omega) 2 (by norm_num))))

/-- Explicit quadratic deficit on the entire reduced segment 1<=tau<=2, for dimensions 6 through 10.
This theorem concerns the reduced family, not arbitrary admissible ambient vectors. -/
theorem reduced_explicit_quadratic_stability (m : ℕ) (hm4 : 4 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) (htau2 : tau ≤ 2) :
    reducedQuadraticConstant m * (tau - 1) ^ 2 ≤ scalarSectionIntegral m 1 - scalarSectionIntegral m tau := by
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < scalarSectionIntegral m 1 := pairEndpointValue_pos.trans (pair_lt_scalar_one m hm4)
  have hPhi := scalarSectionIntegral_nonneg m tau
  have hbound := finite_scalar_large_bound m hm4 hm8 tau htau
  have hgap : 0 ≤ scalarSectionIntegral m 1 - scalarSectionIntegral m tau := sub_nonneg.mpr hbound
  have hpoly := finite_polynomial_gap_lower m hm1 hm8 (tau - 1) (by linarith)
  rw [ite_eq_right (by omega : ¬m ≤ 3), show 1 + (tau - 1) = tau by ring] at hpoly
  have hden : 0 < finiteDen m tau := finiteDen_pos m hm1 tau htau
  have hden2 : 0 < finiteDen m 2 := finiteDen_pos m hm1 2 (by norm_num)
  have hdenle : finiteDen m tau ≤ finiteDen m 2 := by
    have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold finiteDen
    gcongr <;> linarith
  have hsqlower : (Real.pi / 2) ^ 2 * finiteGapCoefficient m * (tau - 1) ^ 2 ≤
      (finiteDen m tau) ^ 2 * ((scalarSectionIntegral m 1) ^ 2 - (scalarSectionIntegral m tau) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left hpoly (sq_nonneg (Real.pi / 2))
    rw [scalarSectionIntegral_finite_sq m hm1 hm8 tau htau, finite_scalar_one_sq m hm4 hm8]
    convert hh using 1 <;> field_simp <;> ring
  have hnonneg : 0 ≤ (scalarSectionIntegral m 1) ^ 2 - (scalarSectionIntegral m tau) ^ 2 := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ hPhi hbound 2)
  have hdenSq := pow_le_pow_left₀ hden.le hdenle 2
  have hprod : (Real.pi / 2) ^ 2 * finiteGapCoefficient m * (tau - 1) ^ 2 ≤
      (2 * scalarSectionIntegral m 1 * (finiteDen m 2) ^ 2) *
        (scalarSectionIntegral m 1 - scalarSectionIntegral m tau) := by
    calc
      _ ≤ (finiteDen m tau) ^ 2 * ((scalarSectionIntegral m 1) ^ 2 - (scalarSectionIntegral m tau) ^ 2) := hsqlower
      _ ≤ (finiteDen m 2) ^ 2 * ((scalarSectionIntegral m 1) ^ 2 - (scalarSectionIntegral m tau) ^ 2) :=
        mul_le_mul_of_nonneg_right hdenSq hnonneg
      _ = ((finiteDen m 2) ^ 2 * (scalarSectionIntegral m 1 - scalarSectionIntegral m tau)) *
          (scalarSectionIntegral m 1 + scalarSectionIntegral m tau) := by ring
      _ ≤ ((finiteDen m 2) ^ 2 * (scalarSectionIntegral m 1 - scalarSectionIntegral m tau)) *
          (2 * scalarSectionIntegral m 1) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hgap)
      _ = _ := by ring
  have hB : 0 < 2 * scalarSectionIntegral m 1 * (finiteDen m 2) ^ 2 := by positivity
  calc
    _ = ((Real.pi / 2) ^ 2 * finiteGapCoefficient m * (tau - 1) ^ 2) /
        (2 * scalarSectionIntegral m 1 * (finiteDen m 2) ^ 2) := by unfold reducedQuadraticConstant; ring
    _ ≤ _ := (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hprod)

#print axioms reducedQuadraticConstant_pos
#print axioms reduced_explicit_quadratic_stability

end SectionProof
