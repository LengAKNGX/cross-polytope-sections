module

public import SectionProof.StationaryProfile
public import SectionProof.RationalMoments
public import SectionProof.SingleCrossing

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def concavityKernel (c t : ℝ) : ℝ :=
  t ^ 4 * (3 - c ^ 2 * t ^ 2) / (1 + c ^ 2 * t ^ 2) ^ 5
noncomputable def concavityWeight {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) : ℝ :=
  sectionKernel a t * (1 + c ^ 2 * t ^ 2) ^ 2

theorem rational_ratio_antitone (A B x y : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + B * y ^ 2) / (1 + A * y ^ 2) ≤ (1 + B * x ^ 2) / (1 + A * x ^ 2) := by
  have hA : 0 ≤ A := hB.trans hAB
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh := mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr (sq_le_sq₀ hx (hx.trans hxy) |>.2 hxy))
  nlinarith

theorem concavityWeight_factor {n : ℕ} (a : Fin n → ℝ) (j k : Fin n)
    (hjk : j ≠ k) (c t : ℝ) :
    concavityWeight a c t =
      ((1 + c ^ 2 * t ^ 2) / (1 + (a j) ^ 2 * t ^ 2)) *
      ((1 + c ^ 2 * t ^ 2) / (1 + (a k) ^ 2 * t ^ 2)) *
      ∏ i ∈ (Finset.univ.erase j).erase k, (1 + (a i) ^ 2 * t ^ 2)⁻¹ := by
  classical
  have hprod : sectionKernel a t =
      ((∏ i ∈ (Finset.univ.erase j).erase k, (1 + (a i) ^ 2 * t ^ 2)⁻¹) *
        (1 + (a k) ^ 2 * t ^ 2)⁻¹) * (1 + (a j) ^ 2 * t ^ 2)⁻¹ := by
    unfold sectionKernel
    rw [← Finset.prod_erase_mul Finset.univ _ (a := j) (Finset.mem_univ j),
      ← Finset.prod_erase_mul (Finset.univ.erase j) _ (a := k) (by simp [hjk.symm])]
  unfold concavityWeight
  rw [hprod]
  simp only [div_eq_mul_inv, pow_two]
  ring

theorem concavityWeight_antitone {n : ℕ} (a : Fin n → ℝ) (j k : Fin n)
    (hjk : j ≠ k) (c : ℝ) (hj : c ^ 2 ≤ (a j) ^ 2) (hk : c ^ 2 ≤ (a k) ^ 2) :
    AntitoneOn (concavityWeight a c) (Ici 0) := by
  classical
  intro x hx y hy hxy
  rw [concavityWeight_factor a j k hjk c y, concavityWeight_factor a j k hjk c x]
  have hrest : (∏ i ∈ (Finset.univ.erase j).erase k, (1 + (a i) ^ 2 * y ^ 2)⁻¹) ≤
      ∏ i ∈ (Finset.univ.erase j).erase k, (1 + (a i) ^ 2 * x ^ 2)⁻¹ := by
    apply Finset.prod_le_prod₀
    · intro i hi; positivity
    · intro i hi
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_left (sq_le_sq₀ hx hy |>.2 hxy) (sq_nonneg (a i))
      linarith
  have hjr := rational_ratio_antitone ((a j) ^ 2) (c ^ 2) x y (sq_nonneg c) hj hx hxy
  have hkr := rational_ratio_antitone ((a k) ^ 2) (c ^ 2) x y (sq_nonneg c) hk hx hxy
  exact mul_le_mul (mul_le_mul hjr hkr (by positivity) (by positivity)) hrest
    (by positivity) (by positivity)

theorem concavityKernel_scaling (c : ℝ) (hc : 0 < c) (t : ℝ) :
    concavityKernel c t = c⁻¹ ^ 4 * concavityKernel 1 (c * t) := by
  unfold concavityKernel
  simp only [one_pow, one_mul, mul_pow]
  field_simp [hc.ne']

theorem integrable_concavityKernel_one : Integrable (concavityKernel 1) := by
  have hh := ((integrable_rational_moment 2 5 (by omega)).const_mul 3).sub
    (integrable_rational_moment 3 5 (by omega))
  convert hh using 1
  ext t
  unfold concavityKernel
  norm_num
  ring

theorem integrable_concavityKernel (c : ℝ) (hc : 0 < c) : Integrable (concavityKernel c) := by
  have hh := (integrable_concavityKernel_one.comp_mul_left' hc.ne').const_mul (c⁻¹ ^ 4)
  simpa only [← concavityKernel_scaling c hc] using hh

theorem integral_concavityKernel_pos (c : ℝ) (hc : 0 < c) :
    0 < ∫ t in Ioi (0 : ℝ), concavityKernel c t := by
  simp_rw [concavityKernel_scaling c hc]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (concavityKernel 1) 0 hc]
  simp only [mul_zero, smul_eq_mul]
  apply mul_pos (by positivity)
  apply mul_pos (by positivity)
  simpa only [concavityKernel, one_pow, one_mul] using concavity_base_kernel_pos

#print axioms concavityWeight_antitone
#print axioms integral_concavityKernel_pos

theorem concavityWeight_pos {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) :
    0 < concavityWeight a c t := by
  unfold concavityWeight
  exact mul_pos (sectionKernel_pos a t) (by positivity)

theorem continuous_concavityKernel (c : ℝ) : Continuous (concavityKernel c) := by
  unfold concavityKernel
  fun_prop (disch := intros; positivity)

theorem continuous_concavityWeight {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Continuous (concavityWeight a c) := by
  exact (continuous_sectionKernel a).mul (by fun_prop)

theorem integrableOn_concavity_weighted {n : ℕ} (a : Fin n → ℝ)
    (j k : Fin n) (hjk : j ≠ k) (c : ℝ) (hc : 0 < c)
    (hj : c ^ 2 ≤ (a j) ^ 2) (hk : c ^ 2 ≤ (a k) ^ 2) :
    IntegrableOn (fun t => concavityKernel c t * concavityWeight a c t) (Ioi 0) := by
  have hanti := concavityWeight_antitone a j k hjk c hj hk
  have hR (t : ℝ) (ht : 0 ≤ t) : concavityWeight a c t ≤ 1 := by
    have hh := hanti (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
    simpa [concavityWeight, sectionKernel] using hh
  apply ((integrable_concavityKernel c hc).integrableOn.norm).mono'
    (((continuous_concavityKernel c).mul (continuous_concavityWeight a c)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖concavityKernel c t * concavityWeight a c t‖ ≤ ‖concavityKernel c t‖
  rw [norm_mul, Real.norm_eq_abs (concavityWeight a c t),
    abs_of_pos (concavityWeight_pos a c t)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hR t ht.le)

/-- The actual signed integral in the second derivative is strictly positive. -/
theorem concavity_weighted_integral_pos {n : ℕ} (a : Fin n → ℝ)
    (j k : Fin n) (hjk : j ≠ k) (c : ℝ) (hc : 0 < c)
    (hj : c ^ 2 ≤ (a j) ^ 2) (hk : c ^ 2 ≤ (a k) ^ 2) :
    0 < ∫ t in Ioi (0 : ℝ), concavityKernel c t * concavityWeight a c t := by
  let T : ℝ := Real.sqrt 3 / c
  have hT : 0 < T := div_pos (Real.sqrt_pos.2 (by norm_num)) hc
  have hsqT : c ^ 2 * T ^ 2 = 3 := by
    dsimp [T]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp
  have hanti := concavityWeight_antitone a j k hjk c hj hk
  have hpoint : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      concavityKernel c t * concavityWeight a c T ≤
        concavityKernel c t * concavityWeight a c t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hle : t ≤ T
    · have hz : c ^ 2 * t ^ 2 ≤ 3 := by
        have hh := mul_le_mul_of_nonneg_left (sq_le_sq₀ ht.le hT.le |>.2 hle) (sq_nonneg c)
        rwa [hsqT] at hh
      have hK : 0 ≤ concavityKernel c t := by
        unfold concavityKernel
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz)) (by positivity)
      exact mul_le_mul_of_nonneg_left (hanti ht.le hT.le hle) hK
    · have hge : T ≤ t := le_of_not_ge hle
      have hz : 3 ≤ c ^ 2 * t ^ 2 := by
        have hh := mul_le_mul_of_nonneg_left (sq_le_sq₀ hT.le ht.le |>.2 hge) (sq_nonneg c)
        rwa [hsqT] at hh
      have hK : concavityKernel c t ≤ 0 := by
        unfold concavityKernel
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (sub_nonpos.mpr hz)) (by positivity)
      exact mul_le_mul_of_nonpos_left (hanti hT.le ht.le hge) hK
  have hi := integral_mono_ae ((integrable_concavityKernel c hc).integrableOn.mul_const
    (concavityWeight a c T)) (integrableOn_concavity_weighted a j k hjk c hc hj hk) hpoint
  rw [integral_mul_const] at hi
  exact (mul_pos (integral_concavityKernel_pos c hc) (concavityWeight_pos a c T)).trans_le hi

#print axioms integrableOn_concavity_weighted
#print axioms concavity_weighted_integral_pos

end SectionProof



