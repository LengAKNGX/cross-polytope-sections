module

public import SectionProof.SecondMomentBound
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def rawScalarKernel (m : ℕ) (tau t : ℝ) : ℝ :=
  (1 + (tau + (m : ℝ)) ^ 2 * t ^ 2)⁻¹ * (1 + tau ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m
noncomputable def rawScalarDerivative (m : ℕ) (tau t : ℝ) : ℝ :=
  -2 * (profileFactor0 (tau + (m : ℝ)) t + profileFactor0 tau t) * rawScalarKernel m tau t

noncomputable def scalarDenominator (m : ℕ) (tau : ℝ) : ℝ := (tau + (m : ℝ)) ^ 2 + tau ^ 2 + m

theorem rawScalarKernel_pos (m : ℕ) (tau t : ℝ) : 0 < rawScalarKernel m tau t := by
  unfold rawScalarKernel; positivity

theorem rawScalarKernel_bound (m : ℕ) (hm : 1 ≤ m) (tau t : ℝ) :
    rawScalarKernel m tau t ≤ (1 + t ^ 2)⁻¹ := by
  have hA : (1 + (tau + (m : ℝ)) ^ 2 * t ^ 2)⁻¹ ≤ (1 : ℝ) :=
    (inv_le_one₀ (by positivity)).2 (by nlinarith [mul_nonneg (sq_nonneg (tau + (m : ℝ))) (sq_nonneg t)])
  have hB : (1 + tau ^ 2 * t ^ 2)⁻¹ ≤ (1 : ℝ) :=
    (inv_le_one₀ (by positivity)).2 (by nlinarith [mul_nonneg (sq_nonneg tau) (sq_nonneg t)])
  have hbase : (1 + t ^ 2)⁻¹ ≤ (1 : ℝ) := (inv_le_one₀ (by positivity)).2 (by nlinarith [sq_nonneg t])
  have hprod : (1 + (tau + (m : ℝ)) ^ 2 * t ^ 2)⁻¹ * (1 + tau ^ 2 * t ^ 2)⁻¹ ≤ (1 : ℝ) := by
    simpa using mul_le_mul hA hB (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  have hpow : ((1 + t ^ 2)⁻¹) ^ m ≤ (1 + t ^ 2)⁻¹ := by
    rw [show m = (m - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hbase)
  exact (mul_le_of_le_one_left (by positivity) hprod).trans hpow

theorem continuous_rawScalarKernel (m : ℕ) (tau : ℝ) : Continuous (rawScalarKernel m tau) := by
  unfold rawScalarKernel; fun_prop (disch := intros; positivity)

theorem integrable_rawScalarKernel (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) : Integrable (rawScalarKernel m tau) := by
  apply integrable_inv_one_add_sq.mono' (continuous_rawScalarKernel m tau).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_pos (rawScalarKernel_pos m tau t)]
  exact rawScalarKernel_bound m hm tau t

theorem hasDerivAt_invQuad (c t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x ^ 2 * t ^ 2)⁻¹)
      (-2 * profileFactor0 c t * (1 + c ^ 2 * t ^ 2)⁻¹) c := by
  have hd := (hasDerivAt_const c (1 : ℝ)).fun_add (((hasDerivAt_id c).fun_pow 2).mul_const (t ^ 2))
  convert hd.inv (by positivity : (1 + c ^ 2 * t ^ 2) ≠ 0) using 1
  · ext x; rfl
  · norm_num [profileFactor0]
    field_simp

theorem hasDerivAt_rawScalarKernel (m : ℕ) (tau t : ℝ) :
    HasDerivAt (fun x => rawScalarKernel m x t) (rawScalarDerivative m tau t) tau := by
  have hb := (hasDerivAt_invQuad (tau + (m : ℝ)) t).comp tau
    ((hasDerivAt_id tau).fun_add (hasDerivAt_const tau (m : ℝ)))
  have ht := hasDerivAt_invQuad tau t
  convert (hb.fun_mul ht).mul_const (((1 + t ^ 2)⁻¹) ^ m) using 1
  · ext x; rfl
  · simp only [Function.comp_def, id_eq, add_zero, mul_one]
    unfold rawScalarDerivative rawScalarKernel
    ring

theorem continuous_rawScalarDerivative (m : ℕ) (tau : ℝ) : Continuous (rawScalarDerivative m tau) := by
  unfold rawScalarDerivative profileFactor0 rawScalarKernel
  fun_prop (disch := intros; positivity)

theorem rawScalarDerivative_bound (m : ℕ) (hm : 1 ≤ m) (d U x t : ℝ)
    (hd : 0 < d) (hdx : d ≤ x) (hxU : x ≤ U) :
    ‖rawScalarDerivative m x t‖ ≤ (2 * (2 * U + (m : ℝ)) / d ^ 2) * (1 + t ^ 2)⁻¹ := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hU : 0 ≤ U := hd.le.trans (hdx.trans hxU)
  have hb := profileFactor0_bound d (x + (m : ℝ)) t hd (by linarith)
  have ht := profileFactor0_bound d x t hd hdx
  have hsum : |profileFactor0 (x + (m : ℝ)) t + profileFactor0 x t| ≤ (2 * U + (m : ℝ)) / d ^ 2 := by
    calc
      _ ≤ |profileFactor0 (x + (m : ℝ)) t| + |profileFactor0 x t| := abs_add_le _ _
      _ ≤ (x + (m : ℝ)) / d ^ 2 + x / d ^ 2 := add_le_add hb ht
      _ = (2 * x + (m : ℝ)) / d ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg d)
  rw [Real.norm_eq_abs, rawScalarDerivative, abs_mul, abs_mul, abs_of_pos (rawScalarKernel_pos m x t)]
  simp only [abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2))
    (rawScalarKernel_bound m hm x t) (rawScalarKernel_pos m x t).le (by positivity)
  convert hmul using 1; ring

theorem rawScalarKernel_integral_differentiation (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    IntegrableOn (rawScalarDerivative m tau) (Ioi 0) ∧
    HasDerivAt (fun x => ∫ t in Ioi (0 : ℝ), rawScalarKernel m x t)
      (∫ t in Ioi (0 : ℝ), rawScalarDerivative m tau t) tau := by
  have hpos : 0 < tau := by linarith
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (tau / 2) (tau + 1))
    (bound := fun t => (2 * (2 * (tau + 1) + (m : ℝ)) / (tau / 2) ^ 2) * (1 + t ^ 2)⁻¹)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall (fun x => (continuous_rawScalarKernel m x).aestronglyMeasurable))
    (integrable_rawScalarKernel m hm tau).integrableOn
    (continuous_rawScalarDerivative m tau).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t x hx => rawScalarDerivative_bound m hm (tau / 2) (tau + 1) x t
      (by linarith) hx.1.le hx.2.le))
    (integrable_inv_one_add_sq.integrableOn.const_mul _)
    (Filter.Eventually.of_forall (fun t x hx => hasDerivAt_rawScalarKernel m x t))

theorem scalarDenominator_pos (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) : 0 < scalarDenominator m tau := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold scalarDenominator
  nlinarith [sq_nonneg (tau + (m : ℝ)), sq_nonneg tau]

theorem hasDerivAt_scalarSqrt (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) :
    HasDerivAt (fun x => Real.sqrt (scalarDenominator m x))
      ((2 * tau + (m : ℝ)) / Real.sqrt (scalarDenominator m tau)) tau := by
  have hd := ((((hasDerivAt_id tau).fun_add (hasDerivAt_const tau (m : ℝ))).fun_pow 2).fun_add
    ((hasDerivAt_id tau).fun_pow 2)).fun_add (hasDerivAt_const tau (m : ℝ))
  convert hd.sqrt (scalarDenominator_pos m hm tau).ne' using 1
  · ext x; rfl
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, add_zero, mul_one]
    change (2 * tau + (m : ℝ)) / Real.sqrt (scalarDenominator m tau) =
      (2 * (tau + (m : ℝ)) + 2 * tau) / (2 * Real.sqrt (scalarDenominator m tau))
    field_simp
    ring

theorem hasDerivAt_scalarSectionIntegral_raw (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    HasDerivAt (scalarSectionIntegral m)
      (((2 * tau + (m : ℝ)) / Real.sqrt (scalarDenominator m tau)) *
        (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t) +
        Real.sqrt (scalarDenominator m tau) * (∫ t in Ioi (0 : ℝ), rawScalarDerivative m tau t)) tau := by
  exact (hasDerivAt_scalarSqrt m hm tau).fun_mul (rawScalarKernel_integral_differentiation m hm tau htau).2

#print axioms rawScalarKernel_integral_differentiation
#print axioms hasDerivAt_scalarSectionIntegral_raw

end SectionProof


