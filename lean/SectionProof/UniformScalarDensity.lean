module

public import SectionProof.UniformScalarAux

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem one_add_sq_pow_le_exp (k : ℕ) (t : ℝ) :
    (1 + t ^ 2) ^ k ≤ Real.exp ((k : ℝ) * t ^ 2) := by
  have hp : (∏ _i : Fin k, (1 + t ^ 2)) ≤ ∏ _i : Fin k, Real.exp (t ^ 2) := by
    apply Finset.prod_le_prod₀
    · intro i hi; positivity
    · intro i hi; simpa [add_comm] using Real.add_one_le_exp (t ^ 2)
  rw [← Real.exp_sum] at hp
  simpa using hp

theorem derivativeDensity_lower_near_zero (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau)
    (t : ℝ) (ht0 : 0 ≤ t) (htU : t ≤ 1 / (tau + (m : ℝ))) :
    Real.exp (-1) / 16 * t ^ 4 ≤ derivativeDensity m (tau + (m : ℝ)) tau t := by
  let b := tau + (m : ℝ)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbpos : 0 < b := by linarith
  have htb : t * b ≤ 1 := (le_div_iff₀ hbpos).1 htU
  have hbt : b ^ 2 * t ^ 2 ≤ 1 := by
    have hh := mul_nonneg (show 0 ≤ 1 - t * b by linarith)
      (show 0 ≤ 1 + t * b by positivity)
    nlinarith
  have hta : tau ^ 2 * t ^ 2 ≤ 1 := by
    have ht2 : tau ^ 2 ≤ b ^ 2 := by dsimp [b]; nlinarith
    have hh := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
    linarith
  have hmB : (m : ℝ) + 1 ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hexp : ((m : ℝ) + 1) * t ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hmB (sq_nonneg t)]
  have hpow : (1 + t ^ 2) ^ (m + 1) ≤ Real.exp 1 := by
    have hh := one_add_sq_pow_le_exp (m + 1) t
    apply hh.trans
    apply Real.exp_le_exp.mpr
    simpa using hexp
  have hA : (1 + b ^ 2 * t ^ 2) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg t)]
  have hB : (1 + tau ^ 2 * t ^ 2) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sq_nonneg tau) (sq_nonneg t)]
  have hAB := mul_le_mul hA hB (by positivity : 0 ≤ (1 + tau ^ 2 * t ^ 2) ^ 2)
    (by norm_num : (0 : ℝ) ≤ 4)
  have hden : (1 + b ^ 2 * t ^ 2) ^ 2 * (1 + tau ^ 2 * t ^ 2) ^ 2 *
      (1 + t ^ 2) ^ (m + 1) ≤ 16 * Real.exp 1 := by
    exact (mul_le_mul hAB hpow (by positivity) (by norm_num)).trans_eq (by ring)
  have hp : 0 < (1 + b ^ 2 * t ^ 2) ^ 2 * (1 + tau ^ 2 * t ^ 2) ^ 2 *
      (1 + t ^ 2) ^ (m + 1) := by positivity
  have hinv := one_div_le_one_div_of_le hp hden
  have hh := mul_le_mul_of_nonneg_left hinv (show 0 ≤ t ^ 4 by positivity)
  change Real.exp (-1) / 16 * t ^ 4 ≤
    t ^ 4 / ((1 + b ^ 2 * t ^ 2) ^ 2 * (1 + tau ^ 2 * t ^ 2) ^ 2 * (1 + t ^ 2) ^ (m + 1))
  convert hh using 1 <;> simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring

theorem integral_derivativeDensity_uniform_lower (m : ℕ) (hm : 1 ≤ m)
    (tau : ℝ) (htau : 1 ≤ tau) :
    Real.exp (-1) / 80 / (tau + (m : ℝ)) ^ 5 ≤
      ∫ t in Ioi (0 : ℝ), derivativeDensity m (tau + (m : ℝ)) tau t := by
  let b := tau + (m : ℝ)
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbpos : 0 < b := by linarith
  have hg : IntegrableOn (derivativeDensity m b tau) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m b tau hb htau 0 (Or.inl rfl)
  have hsub : Ioc (0 : ℝ) (1 / b) ⊆ Ioi 0 := fun t ht => ht.1
  have hf : IntegrableOn (fun t : ℝ => Real.exp (-1) / 16 * t ^ 4) (Ioc 0 (1 / b)) :=
    ((continuous_const.mul (continuous_id.pow 4)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hsmall := setIntegral_mono_on hf (hg.mono_set hsub) measurableSet_Ioc (fun t ht =>
    derivativeDensity_lower_near_zero m hm tau htau t ht.1.le ht.2)
  have hlarge := setIntegral_mono_set hg
    (Filter.Eventually.of_forall (fun t => by unfold derivativeDensity; positivity))
    (Filter.Eventually.of_forall hsub)
  have hval : (∫ t in Ioc (0 : ℝ) (1 / b), Real.exp (-1) / 16 * t ^ 4) =
      Real.exp (-1) / 80 / b ^ 5 := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / b)]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [hval] at hsmall
  exact hsmall.trans hlarge

theorem quantitative_target_integral_bound (m : ℕ) (hm : 9 ≤ m)
    (tau : ℝ) (htau : 1 ≤ tau) :
    ((m : ℝ) - 1) / 20 * (∫ t in Ioi (0 : ℝ), derivativeDensity m (tau + (m : ℝ)) tau t) ≤
      -(∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m tau t) := by
  have hb : 1 ≤ tau + (m : ℝ) := by have hm0 := Nat.cast_nonneg (α := ℝ) m; linarith
  have h0 : IntegrableOn (derivativeDensity m (tau + (m : ℝ)) tau) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 0 (Or.inl rfl)
  have h2 : IntegrableOn (fun t => t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m _ tau hb htau 1 (Or.inr rfl)
  have hM := actual_moment_quantitative_margin m hm tau htau
  unfold derivativeScaledMoment at hM
  rw [← mul_div_assoc] at hM
  have hmul := (div_le_iff₀ (integral_derivativeDensity_pos m _ tau hb htau)).1 hM
  have he : scalarTargetIntegrand m tau = fun t =>
      (tau * (tau + (m : ℝ))) * (t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) -
        ((m : ℝ) - 1) * derivativeDensity m (tau + (m : ℝ)) tau t := by
    ext t; unfold scalarTargetIntegrand; ring
  rw [he, integral_sub (h2.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul]
  linarith

#print axioms integral_derivativeDensity_uniform_lower
#print axioms quantitative_target_integral_bound

end SectionProof
