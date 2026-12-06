module

public import SectionProof.Problem
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def sectionKernel {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ i, (1 + (a i) ^ 2 * t ^ 2)⁻¹

theorem sectionKernel_pos {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    0 < sectionKernel a t := by
  apply Finset.prod_pos
  intro i hi
  positivity

theorem sectionKernel_le_factor {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    sectionKernel a t ≤ (1 + (a i) ^ 2 * t ^ 2)⁻¹ := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_le_one₀
    (f := fun j : Fin n => (1 + (a j) ^ 2 * t ^ 2)⁻¹)
    (Finset.subset_univ ({i} : Finset (Fin n)))
    (fun j _ => by positivity)
    (fun j _ _ => by
      apply (inv_le_one₀ (by positivity : 0 < 1 + (a j) ^ 2 * t ^ 2)).2
      nlinarith [mul_nonneg (sq_nonneg (a j)) (sq_nonneg t)])
  simpa [sectionKernel] using h

theorem continuous_sectionKernel {n : ℕ} (a : Fin n → ℝ) :
    Continuous (sectionKernel a) := by
  unfold sectionKernel
  fun_prop (disch := intros; positivity)

theorem integrable_sectionKernel_of_nonzero {n : ℕ} (a : Fin n → ℝ)
    (i : Fin n) (hi : a i ≠ 0) : Integrable (sectionKernel a) := by
  apply (integrable_inv_one_add_mul_sq hi).mono'
    (continuous_sectionKernel a).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (sectionKernel_pos a t).le]
  simpa [mul_pow] using sectionKernel_le_factor a i t

theorem admissible_has_nonzero {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ i, a i ≠ 0 := by
  by_contra h
  have hz' : ∀ i, a i = 0 := by
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  have hz : (∑ i, (a i) ^ 2) = 0 := by simp [hz']
  linarith [ha.2]

/-- Convergence for the actual original integrand, not an abstract moment bound. -/
theorem integrable_sectionKernel {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    Integrable (sectionKernel a) := by
  obtain ⟨i, hi⟩ := admissible_has_nonzero a ha
  exact integrable_sectionKernel_of_nonzero a i hi

theorem sectionIntegral_pos {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    0 < sectionIntegral a := by
  change 0 < ∫ t in Ioi (0 : ℝ), sectionKernel a t
  apply (integral_pos_iff_support_of_nonneg
    (fun t => (sectionKernel_pos a t).le) (integrable_sectionKernel a ha).integrableOn).2
  have hsupp : Function.support (sectionKernel a) = univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (sectionKernel_pos a t).ne'
  rw [hsupp]
  simp

#print axioms sectionKernel_pos
#print axioms integrable_sectionKernel
#print axioms sectionIntegral_pos

end SectionProof

