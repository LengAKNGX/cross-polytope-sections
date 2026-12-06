module

public import SectionProof.ScalarReduction

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

/-- An unnormalized likelihood-ratio moment comparison, with every integral explicit. -/
theorem antitone_density_second_moment (f R : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hf : IntegrableOn f (Ioi 0)) (h2f : IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0))
    (hRf : IntegrableOn (fun t => f t * R t) (Ioi 0))
    (h2Rf : IntegrableOn (fun t => t ^ 2 * (f t * R t)) (Ioi 0))
    (hfpos : ∀ t, 0 < t → 0 ≤ f t) (hanti : AntitoneOn R (Ici 0))
    (hbase : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = M * (∫ t in Ioi (0 : ℝ), f t)) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 * (f t * R t)) ≤ M * (∫ t in Ioi (0 : ℝ), f t * R t) := by
  let T := Real.sqrt M
  have hT : 0 ≤ T := Real.sqrt_nonneg M
  have hTsq : T ^ 2 = M := Real.sq_sqrt hM.le
  have hleft : IntegrableOn (fun t => t ^ 2 * (f t * R t) - M * (f t * R t)) (Ioi 0) :=
    h2Rf.sub (hRf.const_mul M)
  have hright : IntegrableOn (fun t => R T * (t ^ 2 * f t - M * f t)) (Ioi 0) :=
    (h2f.sub (hf.const_mul M)).const_mul (R T)
  have hcmp : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      t ^ 2 * (f t * R t) - M * (f t * R t) ≤ R T * (t ^ 2 * f t - M * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hle : t ≤ T
    · have hsign : (t ^ 2 - M) * f t ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · have hh := sq_le_sq₀ ht.le hT |>.2 hle; rw [hTsq] at hh; linarith
        · exact hfpos t ht
      have hh := mul_le_mul_of_nonpos_left (hanti ht.le hT hle) hsign
      nlinarith
    · have hge : T ≤ t := le_of_not_ge hle
      have hsign : 0 ≤ (t ^ 2 - M) * f t := by
        apply mul_nonneg
        · have hh := sq_le_sq₀ hT ht.le |>.2 hge; rw [hTsq] at hh; linarith
        · exact hfpos t ht
      have hh := mul_le_mul_of_nonneg_left (hanti hT ht.le hge) hsign
      nlinarith
  have hh := integral_mono_ae hleft hright hcmp
  rw [integral_sub h2Rf (hRf.const_mul M), integral_const_mul, integral_const_mul,
    integral_sub h2f (hf.const_mul M), integral_const_mul, hbase] at hh
  linarith

noncomputable def derivativeDensity (m : ℕ) (b tau t : ℝ) : ℝ :=
  t ^ 4 / ((1 + b ^ 2 * t ^ 2) ^ 2 * (1 + tau ^ 2 * t ^ 2) ^ 2 * (1 + t ^ 2) ^ (m + 1))
noncomputable def firstMomentWeight (b tau t : ℝ) : ℝ :=
  ((1 + t ^ 2) / (1 + b ^ 2 * t ^ 2)) ^ 2 * ((1 + t ^ 2) / (1 + tau ^ 2 * t ^ 2)) ^ 2

theorem firstMomentWeight_antitone (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) :
    AntitoneOn (firstMomentWeight b tau) (Ici 0) := by
  intro x hx y hy hxy
  have hb2 : (1 : ℝ) ≤ b ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have ht2 : (1 : ℝ) ≤ tau ^ 2 := by nlinarith [sq_nonneg (tau - 1)]
  have hbr := rational_ratio_antitone (b ^ 2) 1 x y (by norm_num) hb2 hx hxy
  have htr := rational_ratio_antitone (tau ^ 2) 1 x y (by norm_num) ht2 hx hxy
  unfold firstMomentWeight
  simp only [one_mul] at hbr htr
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbr 2)
    (pow_le_pow_left₀ (by positivity) htr 2) (by positivity) (by positivity)

theorem firstMomentWeight_le_one (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau)
    (t : ℝ) (ht : 0 ≤ t) : firstMomentWeight b tau t ≤ 1 := by
  have hh := firstMomentWeight_antitone b tau hb htau (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
  simpa [firstMomentWeight] using hh

theorem derivativeDensity_factor (m : ℕ) (b tau t : ℝ) : derivativeDensity m b tau t =
    (t ^ 4 / (1 + t ^ 2) ^ (m + 5)) * firstMomentWeight b tau t := by
  unfold derivativeDensity firstMomentWeight
  rw [show m + 5 = (m + 1) + 4 by omega, pow_add]
  field_simp; ring

theorem integrable_derivativeDensity_weight (m : ℕ) (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau)
    (k : ℕ) (hk : k = 0 ∨ k = 1) :
    IntegrableOn (fun t => t ^ (2 * k) * derivativeDensity m b tau t) (Ioi 0) := by
  have hbase : IntegrableOn (fun t : ℝ => t ^ (2 * (k + 2)) / (1 + t ^ 2) ^ (m + 5)) (Ioi 0) :=
    (integrable_rational_moment (k + 2) (m + 5) (by rcases hk with rfl | rfl <;> omega)).integrableOn
  have hc : Continuous (fun t : ℝ => t ^ (2 * k) * derivativeDensity m b tau t) := by
    unfold derivativeDensity
    fun_prop (disch := intros; positivity)
  apply hbase.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold derivativeDensity; positivity)]
  rw [derivativeDensity_factor]
  have hW := firstMomentWeight_le_one b tau hb htau t ht.le
  have hf : 0 ≤ t ^ (2 * k) * (t ^ 4 / (1 + t ^ 2) ^ (m + 5)) := by positivity
  calc
    _ = (t ^ (2 * k) * (t ^ 4 / (1 + t ^ 2) ^ (m + 5))) * firstMomentWeight b tau t := by ring
    _ ≤ _ := mul_le_of_le_one_right hf hW
    _ = _ := by rw [show 2 * (k + 2) = 2 * k + 4 by omega, pow_add]; ring

theorem derivativeDensity_pos (m : ℕ) (b tau t : ℝ) (ht : 0 < t) :
    0 < derivativeDensity m b tau t := by unfold derivativeDensity; positivity

theorem integral_derivativeDensity_pos (m : ℕ) (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) :
    0 < ∫ t in Ioi (0 : ℝ), derivativeDensity m b tau t := by
  apply integral_Ioi_pos_of_pos
  · simpa using integrable_derivativeDensity_weight m b tau hb htau 0 (Or.inl rfl)
  · exact derivativeDensity_pos m b tau

#print axioms antitone_density_second_moment
#print axioms integrable_derivativeDensity_weight
#print axioms integral_derivativeDensity_pos

/-- The first required moment inequality for the concrete derivative density. -/
theorem derivativeDensity_first_moment_bound (m : ℕ) (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 * derivativeDensity m b tau t) /
      (∫ t in Ioi (0 : ℝ), derivativeDensity m b tau t) ≤ 5 / (2 * (m : ℝ) + 3) := by
  let f := fun t : ℝ => t ^ 4 / (1 + t ^ 2) ^ (m + 5)
  let R := firstMomentWeight b tau
  let M : ℝ := 5 / (2 * (m : ℝ) + 3)
  have hM : 0 < M := by dsimp [M]; positivity
  have hf : IntegrableOn f (Ioi 0) := (integrable_rational_moment 2 (m + 5) (by omega)).integrableOn
  have h2f : IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0) := by
    convert (integrable_rational_moment 3 (m + 5) (by omega)).integrableOn (s := Ioi (0 : ℝ)) using 1
    ext t
    dsimp [f]
    ring
  have hG : IntegrableOn (derivativeDensity m b tau) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m b tau hb htau 0 (Or.inl rfl)
  have h2G : IntegrableOn (fun t => t ^ 2 * derivativeDensity m b tau t) (Ioi 0) := by
    simpa using integrable_derivativeDensity_weight m b tau hb htau 1 (Or.inr rfl)
  have hfactor : ∀ t, derivativeDensity m b tau t = f t * R t := derivativeDensity_factor m b tau
  have hRf : IntegrableOn (fun t => f t * R t) (Ioi 0) := by
    simpa only [← hfactor] using hG
  have h2Rf : IntegrableOn (fun t => t ^ 2 * (f t * R t)) (Ioi 0) := by
    simpa only [← hfactor] using h2G
  have hbase : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = M * (∫ t in Ioi (0 : ℝ), f t) := by
    have hr := rational_moment_recurrence (m + 1)
    rw [show m + 1 + 4 = m + 5 by omega] at hr
    norm_num only [Nat.cast_add, Nat.cast_one] at hr
    have he : (fun t : ℝ => t ^ 2 * f t) = (fun t => t ^ 6 / (1 + t ^ 2) ^ (m + 5)) := by
      ext t; dsimp [f]; ring
    rw [he]
    dsimp [f, M]
    have hd : 0 < 2 * (m : ℝ) + 3 := by positivity
    field_simp
    nlinarith [hr]
  have hh := antitone_density_second_moment f R M hM hf h2f hRf h2Rf
    (fun t ht => by dsimp [f]; positivity) (firstMomentWeight_antitone b tau hb htau) hbase
  simp_rw [← hfactor] at hh
  exact (div_le_iff₀ (integral_derivativeDensity_pos m b tau hb htau)).2 hh

#print axioms derivativeDensity_first_moment_bound

end SectionProof



