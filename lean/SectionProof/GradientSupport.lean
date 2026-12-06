module

public import SectionProof.KernelSupport

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem admissible_has_two_nonzero {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ j k, j ≠ k ∧ a j ≠ 0 ∧ a k ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := admissible_has_nonzero a ha
  have hh : ∃ k, k ≠ j ∧ a k ≠ 0 := by
    by_contra h
    have hz : ∀ k, k ≠ j → a k = 0 := by
      intro k hkj
      by_contra hk
      exact h ⟨k, hkj, hk⟩
    have hsum : (∑ k, a k) = a j := by
      apply Finset.sum_eq_single j
      · exact fun k _ hkj => hz k hkj
      · simp
    have ha0 := ha.1
    rw [hsum] at ha0
    exact hj ha0
  obtain ⟨k, hkj, hk⟩ := hh
  exact ⟨j, k, Ne.symm hkj, hj, hk⟩

theorem sectionKernel_le_two_factors {n : ℕ} (a : Fin n → ℝ)
    (j k : Fin n) (hjk : j ≠ k) (t : ℝ) :
    sectionKernel a t ≤ (1 + (a j) ^ 2 * t ^ 2)⁻¹ * (1 + (a k) ^ 2 * t ^ 2)⁻¹ := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_le_one₀
    (f := fun i : Fin n => (1 + (a i) ^ 2 * t ^ 2)⁻¹)
    (Finset.subset_univ ({j, k} : Finset (Fin n)))
    (fun i _ => by positivity)
    (fun i _ _ => by
      apply (inv_le_one₀ (by positivity : 0 < 1 + (a i) ^ 2 * t ^ 2)).2
      nlinarith [mul_nonneg (sq_nonneg (a i)) (sq_nonneg t)])
  simpa [sectionKernel, Finset.prod_pair hjk] using h

noncomputable def sectionWeight {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  t ^ 2 * sectionKernel a t / (1 + (a i) ^ 2 * t ^ 2)

noncomputable def sectionGradient {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(∫ t in Ioi (0 : ℝ), sectionWeight a i t)

theorem sectionWeight_nonneg {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    0 ≤ sectionWeight a i t := by
  unfold sectionWeight
  exact div_nonneg (mul_nonneg (sq_nonneg t) (sectionKernel_pos a t).le) (by positivity)

theorem sectionWeight_bound {n : ℕ} (a : Fin n → ℝ) (i j k : Fin n)
    (hjk : j ≠ k) (hk : a k ≠ 0) (t : ℝ) :
    sectionWeight a i t ≤ ((a k) ^ 2)⁻¹ * (1 + (a j) ^ 2 * t ^ 2)⁻¹ := by
  have htw := sectionKernel_le_two_factors a j k hjk t
  have hfrac : t ^ 2 * (1 + (a k) ^ 2 * t ^ 2)⁻¹ ≤ ((a k) ^ 2)⁻¹ := by
    suffices hh : t ^ 2 / (1 + (a k) ^ 2 * t ^ 2) ≤ 1 / (a k) ^ 2 by
      simpa only [div_eq_mul_inv, one_mul] using hh
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hk)).2
    nlinarith
  have hden : (1 + (a i) ^ 2 * t ^ 2)⁻¹ ≤ (1 : ℝ) := by
    apply (inv_le_one₀ (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg (a i)) (sq_nonneg t)]
  calc
    sectionWeight a i t ≤ t ^ 2 * sectionKernel a t := by
      unfold sectionWeight
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg t) (sectionKernel_pos a t).le) hden
    _ ≤ t ^ 2 * ((1 + (a j) ^ 2 * t ^ 2)⁻¹ * (1 + (a k) ^ 2 * t ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left htw (sq_nonneg t)
    _ = (t ^ 2 * (1 + (a k) ^ 2 * t ^ 2)⁻¹) * (1 + (a j) ^ 2 * t ^ 2)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (by positivity)

theorem integrable_sectionWeight {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) (i : Fin n) :
    Integrable (sectionWeight a i) := by
  obtain ⟨j, k, hjk, hj, hk⟩ := admissible_has_two_nonzero a ha
  have hc : Continuous (sectionWeight a i) := by
    unfold sectionWeight
    apply Continuous.div₀
    · exact (continuous_id.pow 2).mul (continuous_sectionKernel a)
    · fun_prop
    · intro t
      positivity
  apply ((integrable_inv_one_add_mul_sq hj).const_mul (((a k) ^ 2)⁻¹)).mono'
    hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (sectionWeight_nonneg a i t)]
  simpa [mul_pow] using sectionWeight_bound a i j k hjk hk t

noncomputable def supportKernel {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) : ℝ :=
  sectionKernel a t - ∑ i, sectionWeight a i t * ((b i) ^ 2 - (a i) ^ 2)

theorem supportKernel_eq {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) :
    supportKernel a b t = sectionKernel a t *
      (1 - ∑ i, ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2)) := by
  unfold supportKernel sectionWeight
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem integrable_supportKernel {n : ℕ} (a b : Fin n → ℝ) (ha : Admissible a) :
    Integrable (supportKernel a b) := by
  apply (integrable_sectionKernel a ha).sub
  exact integrable_finsetSum Finset.univ
    (fun i _ => (integrable_sectionWeight a ha i).mul_const _)

theorem integral_supportKernel {n : ℕ} (a b : Fin n → ℝ) (ha : Admissible a) :
    (∫ t in Ioi (0 : ℝ), supportKernel a b t) =
      sectionIntegral a + ∑ i, sectionGradient a i * ((b i) ^ 2 - (a i) ^ 2) := by
  have hsum : IntegrableOn
      (fun t : ℝ => ∑ i, sectionWeight a i t * ((b i) ^ 2 - (a i) ^ 2)) (Ioi 0) :=
    integrable_finsetSum Finset.univ
    (fun i _ => (integrable_sectionWeight a ha i).integrableOn.mul_const
      ((b i) ^ 2 - (a i) ^ 2))
  unfold supportKernel
  rw [integral_sub (integrable_sectionKernel a ha).integrableOn hsum,
    integral_finsetSum Finset.univ (fun i _ =>
      (integrable_sectionWeight a ha i).integrableOn.mul_const ((b i) ^ 2 - (a i) ^ 2))]
  simp only [integral_mul_const, sectionGradient, neg_mul, Finset.sum_neg_distrib]
  rfl

/-- Global linearization for the actual improper integral. -/
theorem sectionIntegral_support {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b) :
    sectionIntegral a + ∑ i, sectionGradient a i * ((b i) ^ 2 - (a i) ^ 2) ≤
      sectionIntegral b := by
  rw [← integral_supportKernel a b ha]
  apply integral_mono (integrable_supportKernel a b ha).integrableOn
    (integrable_sectionKernel b hb).integrableOn
  intro t
  rw [supportKernel_eq]
  exact sectionKernel_support a b t

/-- A maximizer also maximizes the gradient diagonal quadratic form. -/
theorem maximal_gradient_quadratic_bound {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (b : Fin n → ℝ) (hb : Admissible b) :
    (∑ i, sectionGradient a i * (b i) ^ 2) ≤ ∑ i, sectionGradient a i * (a i) ^ 2 := by
  have hs := sectionIntegral_support a b ha hb
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hs
  linarith [hmax b hb]

#print axioms integrable_sectionWeight
#print axioms sectionIntegral_support
#print axioms maximal_gradient_quadratic_bound

end SectionProof

