module

public import SectionProof.TwoFactorMoments
public import SectionProof.ScalarBounds

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem residualMomentWeight_antitone (m : ℕ) :
    AntitoneOn (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ (m + 1)) (Ici 0) := by
  intro x hx y hy hxy
  apply pow_le_pow_left₀ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  have hh := sq_le_sq₀ hx hy |>.2 hxy
  linarith

theorem derivativeDensity_second_factor (m : ℕ) (b tau t : ℝ) :
    derivativeDensity m b tau t = twoFactorMoment b tau 2 t * ((1 + t ^ 2)⁻¹) ^ (m + 1) := by
  unfold derivativeDensity twoFactorMoment
  simp only [Nat.reduceMul, mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- The second required moment inequality for the concrete derivative density. -/
theorem derivativeDensity_second_moment_bound (m : ℕ) (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 * derivativeDensity m b tau t) /
      (∫ t in Ioi (0 : ℝ), derivativeDensity m b tau t) ≤
        (((b ^ 2 + tau ^ 2) / (b * tau) + 3) / (b * tau)) := by
  let f := twoFactorMoment b tau 2
  let R := fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ (m + 1)
  let M := (((b ^ 2 + tau ^ 2) / (b * tau) + 3) / (b * tau))
  have hq : 0 < b * tau := mul_pos (by linarith) (by linarith)
  have hM : 0 < M := by dsimp [M]; positivity
  have hf : IntegrableOn f (Ioi 0) := (integrable_twoFactorMoment b tau hb htau 2 (by omega)).integrableOn
  have h2eq : (fun t : ℝ => t ^ 2 * f t) = twoFactorMoment b tau 3 := by
    ext t; dsimp [f, twoFactorMoment]; ring
  have h2f : IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0) := by
    rw [h2eq]
    exact (integrable_twoFactorMoment b tau hb htau 3 (by omega)).integrableOn
  have hfactor : ∀ t, derivativeDensity m b tau t = f t * R t := derivativeDensity_second_factor m b tau
  have hRf : IntegrableOn (fun t => f t * R t) (Ioi 0) := by
    simp_rw [← hfactor]
    simpa using integrable_derivativeDensity_weight m b tau hb htau 0 (Or.inl rfl)
  have h2Rf : IntegrableOn (fun t => t ^ 2 * (f t * R t)) (Ioi 0) := by
    simp_rw [← hfactor]
    simpa using integrable_derivativeDensity_weight m b tau hb htau 1 (Or.inr rfl)
  have hbase : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = M * (∫ t in Ioi (0 : ℝ), f t) := by
    rw [h2eq]
    exact twoFactorMoment_recurrence b tau hb htau
  have hh := antitone_density_second_moment f R M hM hf h2f hRf h2Rf
    (fun t ht => by dsimp [f, twoFactorMoment]; positivity) (residualMomentWeight_antitone m) hbase
  simp_rw [← hfactor] at hh
  exact (div_le_iff₀ (integral_derivativeDensity_pos m b tau hb htau)).2 hh

noncomputable def derivativeScaledMoment (m : ℕ) (tau : ℝ) : ℝ :=
  (tau * (tau + (m : ℝ))) *
    ((∫ t in Ioi (0 : ℝ), t ^ 2 * derivativeDensity m (tau + (m : ℝ)) tau t) /
      (∫ t in Ioi (0 : ℝ), derivativeDensity m (tau + (m : ℝ)) tau t))

theorem actual_two_moment_bounds (m : ℕ) (tau : ℝ) (htau : 1 ≤ tau) :
    derivativeScaledMoment m tau ≤ 5 * (tau * (tau + (m : ℝ))) / (2 * (m : ℝ) + 3) ∧
      derivativeScaledMoment m tau ≤ 5 + (m : ℝ) ^ 2 / (tau * (tau + (m : ℝ))) := by
  have hb : 1 ≤ tau + (m : ℝ) := by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hq : 0 < tau * (tau + (m : ℝ)) := mul_pos (by linarith) (by linarith)
  constructor
  · have hh := mul_le_mul_of_nonneg_left (derivativeDensity_first_moment_bound m _ tau hb htau) hq.le
    unfold derivativeScaledMoment
    convert hh using 1; ring
  · have hh := mul_le_mul_of_nonneg_left (derivativeDensity_second_moment_bound m _ tau hb htau) hq.le
    unfold derivativeScaledMoment
    apply hh.trans_eq
    field_simp
    ring

theorem actual_large_dimension_moment_target (m : ℕ) (hm : 9 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    derivativeScaledMoment m tau < (m : ℝ) - 1 := by
  have hmr : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 < tau * (tau + (m : ℝ)) := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨hfirst, hsecond⟩ := actual_two_moment_bounds m tau htau
  exact two_moment_bounds_imply_target m _ _ hmr hq hfirst hsecond

#print axioms derivativeDensity_second_moment_bound
#print axioms actual_two_moment_bounds
#print axioms actual_large_dimension_moment_target

end SectionProof

