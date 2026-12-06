module

public import SectionProof.FiniteClosedForms

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def finiteN (m : ℕ) (tau : ℝ) : ℝ :=
  (tau + (m : ℝ)) ^ 2 * finiteP m (tau + (m : ℝ)) * (tau + 1) ^ m -
    tau ^ 2 * finiteP m tau * (tau + (m : ℝ) + 1) ^ m
noncomputable def finiteDen (m : ℕ) (tau : ℝ) : ℝ :=
  (m : ℝ) * (2 * tau + (m : ℝ)) * (tau + (m : ℝ) + 1) ^ m * (tau + 1) ^ m

theorem finiteDen_pos (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) : 0 < finiteDen m tau := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < tau := by linarith
  unfold finiteDen
  positivity

theorem scalarIntegral_partialFractions (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    ((tau + (m : ℝ)) ^ 2 - tau ^ 2) * (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t) =
      (tau + (m : ℝ)) ^ 2 * partialIntegral m (tau + (m : ℝ)) - tau ^ 2 * partialIntegral m tau := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb : 0 < tau + (m : ℝ) := by linarith
  have ht : 0 < tau := by linarith
  have he : (fun t => ((tau + (m : ℝ)) ^ 2 - tau ^ 2) * rawScalarKernel m tau t) =
      (fun t => (tau + (m : ℝ)) ^ 2 * ((1 + (tau + (m : ℝ)) ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m) -
        tau ^ 2 * ((1 + tau ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m)) := by
    ext t
    unfold rawScalarKernel
    simp only [inv_pow]
    field_simp <;> ring
  have hh := congrArg (fun f : ℝ → ℝ => ∫ t in Ioi (0 : ℝ), f t) he
  rw [integral_const_mul,
    integral_sub ((integrable_partialIntegral m _ hb).integrableOn.const_mul _)
      ((integrable_partialIntegral m tau ht).integrableOn.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  exact hh

theorem scalarSectionIntegral_finite_closed (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) :
    scalarSectionIntegral m tau = (Real.pi / 2) * Real.sqrt (scalarDenominator m tau) * finiteN m tau / finiteDen m tau := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hb : 1 ≤ tau + (m : ℝ) := by linarith
  have hr := scalarIntegral_partialFractions m hm1 tau htau
  rw [partialIntegral_finite_closed_ge m hm1 hm8 _ hb,
    partialIntegral_finite_closed_ge m hm1 hm8 tau htau] at hr
  have hc : 0 < (tau + (m : ℝ)) ^ 2 - tau ^ 2 := by nlinarith
  have hJ : (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t) =
      ((tau + (m : ℝ)) ^ 2 * ((Real.pi / 2) * finiteP m (tau + (m : ℝ)) / (tau + (m : ℝ) + 1) ^ m) -
        tau ^ 2 * ((Real.pi / 2) * finiteP m tau / (tau + 1) ^ m)) /
          ((tau + (m : ℝ)) ^ 2 - tau ^ 2) := by
    apply (eq_div_iff hc.ne').2
    linarith
  change Real.sqrt (scalarDenominator m tau) * (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t) = _
  rw [hJ]
  unfold finiteN finiteDen
  field_simp <;> ring

theorem scalarSectionIntegral_finite_sq (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (tau : ℝ) (htau : 1 ≤ tau) :
    (scalarSectionIntegral m tau) ^ 2 = (Real.pi / 2) ^ 2 *
      (scalarDenominator m tau * (finiteN m tau) ^ 2 / (finiteDen m tau) ^ 2) := by
  rw [scalarSectionIntegral_finite_closed m hm1 hm8 tau htau, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (scalarDenominator_pos m hm1 tau).le]
  ring

#print axioms scalarSectionIntegral_finite_closed

end SectionProof
