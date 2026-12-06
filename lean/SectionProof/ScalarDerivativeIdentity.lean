module

public import SectionProof.ScalarDifferentiation

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def scalarRadialDerivative (m : ℕ) (tau t : ℝ) : ℝ :=
  rawScalarKernel m tau t - 2 * t ^ 2 * rawScalarKernel m tau t *
    ((tau + (m : ℝ)) ^ 2 / (1 + (tau + (m : ℝ)) ^ 2 * t ^ 2) +
      tau ^ 2 / (1 + tau ^ 2 * t ^ 2) + (m : ℝ) / (1 + t ^ 2))
noncomputable def scalarTargetIntegrand (m : ℕ) (tau t : ℝ) : ℝ :=
  (tau * (tau + (m : ℝ)) * t ^ 2 - ((m : ℝ) - 1)) * derivativeDensity m (tau + (m : ℝ)) tau t
noncomputable def scalarPrefactor (m : ℕ) (tau : ℝ) : ℝ :=
  2 * (m : ℝ) * (2 * tau + (m : ℝ)) * (tau + (m : ℝ) + 1) * (tau - 1)

theorem hasDerivAt_scalarRadialPrimitive (m : ℕ) (hm : 1 ≤ m) (tau t : ℝ) :
    HasDerivAt (fun x => x * rawScalarKernel m tau x) (scalarRadialDerivative m tau t) t := by
  have hb := (hasDerivAt_const t (1 : ℝ)).fun_add
    (((hasDerivAt_id t).fun_pow 2).const_mul ((tau + (m : ℝ)) ^ 2))
  have ht := (hasDerivAt_const t (1 : ℝ)).fun_add
    (((hasDerivAt_id t).fun_pow 2).const_mul (tau ^ 2))
  have h1 := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).fun_pow 2)
  have hpow : (1 + t ^ 2) ^ m = (1 + t ^ 2) ^ (m - 1) * (1 + t ^ 2) := by
    rw [← pow_succ]; congr 1; omega
  convert (hasDerivAt_id t).fun_div ((hb.fun_mul ht).fun_mul (h1.fun_pow m)) (by positivity) using 1
  · ext x
    unfold rawScalarKernel
    simp only [id_eq, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, zero_add]
    unfold scalarRadialDerivative rawScalarKernel
    simp only [inv_pow, hpow]
    field_simp <;> ring

theorem scalarDerivative_pointwise_identity (m : ℕ) (tau t : ℝ) :
    scalarDenominator m tau * rawScalarDerivative m tau t +
      (2 * tau + (m : ℝ)) * rawScalarKernel m tau t -
      (2 * tau + (m : ℝ)) * scalarRadialDerivative m tau t =
        scalarPrefactor m tau * scalarTargetIntegrand m tau t := by
  unfold scalarDenominator rawScalarDerivative scalarRadialDerivative scalarPrefactor scalarTargetIntegrand
    rawScalarKernel profileFactor0 derivativeDensity
  simp only [inv_pow, pow_succ]
  field_simp; ring

theorem integrableOn_scalarTargetIntegrand (m : ℕ) (tau : ℝ) (htau : 1 ≤ tau) :
    IntegrableOn (scalarTargetIntegrand m tau) (Ioi 0) := by
  have hb : 1 ≤ tau + (m : ℝ) := by have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h0 : IntegrableOn (derivativeDensity m (tau + (m : ℝ)) tau) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 0 (Or.inl rfl)
  have h2 : IntegrableOn (fun t => t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 1 (Or.inr rfl)
  have he : scalarTargetIntegrand m tau = fun t =>
      (tau * (tau + (m : ℝ))) * (t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) -
        ((m : ℝ) - 1) * derivativeDensity m (tau + (m : ℝ)) tau t := by
    ext t; unfold scalarTargetIntegrand; ring
  rw [he]
  exact (h2.const_mul _).sub (h0.const_mul _)

theorem integrableOn_scalarRadialDerivative (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    IntegrableOn (scalarRadialDerivative m tau) (Ioi 0) := by
  have hc : 0 < 2 * tau + (m : ℝ) := by have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hrepr : scalarRadialDerivative m tau = fun t =>
      (scalarDenominator m tau * rawScalarDerivative m tau t +
        (2 * tau + (m : ℝ)) * rawScalarKernel m tau t -
          scalarPrefactor m tau * scalarTargetIntegrand m tau t) / (2 * tau + (m : ℝ)) := by
    ext t
    apply (eq_div_iff hc.ne').2
    nlinarith [scalarDerivative_pointwise_identity m tau t]
  rw [hrepr]
  exact ((((rawScalarKernel_integral_differentiation m hm tau htau).1.const_mul _).add
    ((integrable_rawScalarKernel m hm tau).integrableOn.const_mul _)).sub
      ((integrableOn_scalarTargetIntegrand m tau htau).const_mul _)).div_const _

theorem scalarRadialPrimitive_tendsto (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) :
    Tendsto (fun t => t * rawScalarKernel m tau t) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun t : ℝ => 1 / t)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (by linarith) (rawScalarKernel_pos m tau t).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    calc
      _ ≤ t * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (rawScalarKernel_bound m hm tau t) (by linarith)
      _ = t / (1 + t ^ 2) := by rw [div_eq_mul_inv]
      _ ≤ 1 / t := (div_le_div_iff₀ (by positivity) (by linarith : 0 < t)).2 (by nlinarith)
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem integral_scalarRadialDerivative_zero (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    (∫ t in Ioi (0 : ℝ), scalarRadialDerivative m tau t) = 0 := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ht : t ∈ Ici (0 : ℝ)) => hasDerivAt_scalarRadialPrimitive m hm tau t)
    (integrableOn_scalarRadialDerivative m hm tau htau) (scalarRadialPrimitive_tendsto m hm tau)
  simpa using hh

theorem scalarDerivative_integral_identity (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarDenominator m tau * (∫ t in Ioi (0 : ℝ), rawScalarDerivative m tau t) +
      (2 * tau + (m : ℝ)) * (∫ t in Ioi (0 : ℝ), rawScalarKernel m tau t) =
        scalarPrefactor m tau * (∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m tau t) := by
  have hd := (rawScalarKernel_integral_differentiation m hm tau htau).1
  have h0 := (integrable_rawScalarKernel m hm tau).integrableOn (s := Ioi (0 : ℝ))
  have hr := integrableOn_scalarRadialDerivative m hm tau htau
  have he : (fun t => scalarDenominator m tau * rawScalarDerivative m tau t +
      (2 * tau + (m : ℝ)) * rawScalarKernel m tau t - (2 * tau + (m : ℝ)) * scalarRadialDerivative m tau t) =
      (fun t => scalarPrefactor m tau * scalarTargetIntegrand m tau t) :=
    funext (scalarDerivative_pointwise_identity m tau)
  have hsum : IntegrableOn (fun t => scalarDenominator m tau * rawScalarDerivative m tau t +
      (2 * tau + (m : ℝ)) * rawScalarKernel m tau t) (Ioi 0) := (hd.const_mul _).add (h0.const_mul _)
  have hh := congrArg (fun f : ℝ → ℝ => ∫ t in Ioi (0 : ℝ), f t) he
  rw [integral_sub hsum (hr.const_mul _), integral_add (hd.const_mul _) (h0.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_scalarRadialDerivative_zero m hm tau htau, mul_zero, sub_zero] at hh
  exact hh

/-- Exact derivative identity with every improper integral justified. -/
theorem hasDerivAt_scalarSectionIntegral_factored (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    HasDerivAt (scalarSectionIntegral m)
      (scalarPrefactor m tau / Real.sqrt (scalarDenominator m tau) *
        (∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m tau t)) tau := by
  have hD := scalarDenominator_pos m hm tau
  have hroot : 0 < Real.sqrt (scalarDenominator m tau) := Real.sqrt_pos.2 hD
  have heq := scalarDerivative_integral_identity m hm tau htau
  have hsquare := Real.sq_sqrt hD.le
  convert hasDerivAt_scalarSectionIntegral_raw m hm tau htau using 1
  field_simp
  nlinarith [congrArg (fun x => x * (∫ t in Ioi (0 : ℝ), rawScalarDerivative m tau t)) hsquare]

#print axioms integral_scalarRadialDerivative_zero
#print axioms hasDerivAt_scalarSectionIntegral_factored

end SectionProof

