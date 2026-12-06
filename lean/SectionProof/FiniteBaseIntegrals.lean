module

public import SectionProof.CandidateValues

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def baseMoment (m : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2)⁻¹) ^ m
noncomputable def baseRatio : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => ((2 * ((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1))) * baseRatio (k + 1)
noncomputable def partialIntegral (m : ℕ) (c : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 + c ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m

theorem integrable_baseMoment (m : ℕ) (hm : 1 ≤ m) : Integrable (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ m) := by
  simpa [inv_pow] using integrable_rational_moment 0 m (by omega)

theorem baseMoment_one : baseMoment 1 = Real.pi / 2 := by
  simp [baseMoment]

theorem hasDerivAt_basePrimitive (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x / (1 + x ^ 2) ^ m)
      ((1 - 2 * (m : ℝ)) * ((1 + t ^ 2)⁻¹) ^ m +
        (2 * (m : ℝ)) * ((1 + t ^ 2)⁻¹) ^ (m + 1)) t := by
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).fun_pow 2)
  have hpow : (1 + t ^ 2) ^ m = (1 + t ^ 2) ^ (m - 1) * (1 + t ^ 2) := by
    rw [← pow_succ]; congr 1; omega
  convert (hasDerivAt_id t).fun_div (hd.fun_pow m) (by positivity) using 1
  · ext x; rfl
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one, zero_add, inv_pow, pow_succ]
    field_simp
    simp only [hpow]
    ring

theorem basePrimitive_tendsto (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun t : ℝ => t / (1 + t ^ 2) ^ m) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun t : ℝ => 1 / t)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpow : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ (by nlinarith [sq_nonneg t] : 1 ≤ 1 + t ^ 2) hm
    apply (div_le_div_iff₀ (by positivity) (by linarith : 0 < t)).2
    nlinarith
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem baseMoment_recurrence (m : ℕ) (hm : 1 ≤ m) :
    (2 * (m : ℝ)) * baseMoment (m + 1) = (2 * (m : ℝ) - 1) * baseMoment m := by
  have h0 := (integrable_baseMoment m hm).integrableOn (s := Ioi (0 : ℝ))
  have h1 := (integrable_baseMoment (m + 1) (by omega)).integrableOn (s := Ioi (0 : ℝ))
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ht : t ∈ Ici (0 : ℝ)) => hasDerivAt_basePrimitive m hm t)
    ((h0.const_mul (1 - 2 * (m : ℝ))).add (h1.const_mul (2 * (m : ℝ)))) (basePrimitive_tendsto m hm)
  change (∫ t in Ioi (0 : ℝ), (1 - 2 * (m : ℝ)) * ((1 + t ^ 2)⁻¹) ^ m +
    (2 * (m : ℝ)) * ((1 + t ^ 2)⁻¹) ^ (m + 1)) = _ at hh
  rw [integral_add (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul] at hh
  simp only [zero_div, sub_zero] at hh
  change (1 - 2 * (m : ℝ)) * baseMoment m + (2 * (m : ℝ)) * baseMoment (m + 1) = 0 at hh
  linarith

theorem baseRatio_succ (m : ℕ) (hm : 1 ≤ m) :
    baseRatio (m + 1) = ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) * baseRatio m := by
  cases m with
  | zero => omega
  | succ k => simp only [baseRatio, Nat.cast_add, Nat.cast_one]

theorem baseMoment_closed (m : ℕ) (hm : 1 ≤ m) : baseMoment m = (Real.pi / 2) * baseRatio m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m; simpa [baseRatio] using baseMoment_one
    · have hm1 : 1 ≤ m := by omega
      have hr := baseMoment_recurrence m hm1
      rw [ih hm1] at hr
      rw [baseRatio_succ m hm1]
      have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      field_simp
      nlinarith [hr]

theorem integrable_partialIntegral (m : ℕ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => (1 + c ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m) := by
  have hcont : Continuous (fun t : ℝ => (1 + c ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m) := by
    fun_prop (disch := intros; positivity)
  apply (integrable_inv_one_add_mul_sq hc.ne').mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb : ((1 + t ^ 2)⁻¹) ^ m ≤ (1 : ℝ) := pow_le_one₀ (by positivity)
    ((inv_le_one₀ (by positivity)).2 (by nlinarith [sq_nonneg t]))
  simpa only [mul_pow] using mul_le_of_le_one_right (by positivity : 0 ≤ (1 + c ^ 2 * t ^ 2)⁻¹) hb

theorem partialIntegral_zero (c : ℝ) (hc : 0 < c) : partialIntegral 0 c = (Real.pi / 2) / c := by
  unfold partialIntegral
  simp only [pow_zero, mul_one]
  have he : (fun t : ℝ => (1 + c ^ 2 * t ^ 2)⁻¹) = (fun t => (1 + (c * t) ^ 2)⁻¹) := by
    ext t; rw [mul_pow]
  rw [he, integral_comp_mul_left_Ioi (fun t : ℝ => (1 + t ^ 2)⁻¹) 0 hc]
  simp
  ring

theorem partialIntegral_recurrence (m : ℕ) (c : ℝ) (hc : 0 < c) :
    (c ^ 2 - 1) * partialIntegral (m + 1) c = c ^ 2 * partialIntegral m c - baseMoment (m + 1) := by
  have he : (fun t : ℝ => (c ^ 2 - 1) * ((1 + c ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ (m + 1))) =
      (fun t => c ^ 2 * ((1 + c ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m) - ((1 + t ^ 2)⁻¹) ^ (m + 1)) := by
    ext t
    simp only [inv_pow, pow_succ]
    field_simp <;> ring
  have hh := congrArg (fun f : ℝ → ℝ => ∫ t in Ioi (0 : ℝ), f t) he
  rw [integral_const_mul,
    integral_sub ((integrable_partialIntegral m c hc).integrableOn.const_mul _)
      (integrable_baseMoment (m + 1) (by omega)).integrableOn, integral_const_mul] at hh
  exact hh

theorem partialIntegral_one (c : ℝ) (hc : 1 < c) : partialIntegral 1 c = (Real.pi / 2) / (c + 1) := by
  have hr := partialIntegral_recurrence 0 c (by linarith)
  rw [partialIntegral_zero c (by linarith), baseMoment_one] at hr
  have hcoef : 0 < c ^ 2 - 1 := by nlinarith
  apply mul_left_cancel₀ hcoef.ne'
  rw [hr]
  field_simp
  ring

#print axioms baseMoment_closed
#print axioms partialIntegral_recurrence
#print axioms partialIntegral_one

end SectionProof

