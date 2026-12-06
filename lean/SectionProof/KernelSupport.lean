module

public import SectionProof.SectionIntegrability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace SectionProof

/-- A finite positive-product inequality giving a global supporting affine function. -/
theorem inverse_product_support {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) :
    1 - (∑ i, (r i - 1)) ≤ (∏ i, r i)⁻¹ := by
  classical
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hs : (∑ i, Real.log (r i)) ≤ ∑ i, (r i - 1) :=
    Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hr i))
  have hl : Real.log (∏ i, r i) = ∑ i, Real.log (r i) :=
    Real.log_prod (fun i _ => (hr i).ne')
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, hl] at hi
  linarith

theorem inverse_product_support_strict {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hne : ∃ i, r i ≠ 1) :
    1 - (∑ i, (r i - 1)) < (∏ i, r i)⁻¹ := by
  classical
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hs : (∑ i, Real.log (r i)) < ∑ i, (r i - 1) := by
    apply Finset.sum_lt_sum
    · exact fun i _ => Real.log_le_sub_one_of_pos (hr i)
    · obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_univ i, Real.log_lt_sub_one_of_pos (hr i) hi⟩
  have hl : Real.log (∏ i, r i) = ∑ i, Real.log (r i) :=
    Real.log_prod (fun i _ => (hr i).ne')
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, hl] at hi
  linarith

/-- The actual original kernel has a global quadratic support inequality. -/
theorem sectionKernel_support {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) :
    sectionKernel a t *
        (1 - ∑ i, ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2)) ≤
      sectionKernel b t := by
  classical
  let r := fun i : Fin n => (1 + (b i) ^ 2 * t ^ 2) / (1 + (a i) ^ 2 * t ^ 2)
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
  have he : sectionKernel a t * (∏ i, r i)⁻¹ = sectionKernel b t := by
    dsimp [r, sectionKernel]
    simp only [Finset.prod_div_distrib, Finset.prod_inv_distrib]
    have hpa : (∏ i, (1 + (a i) ^ 2 * t ^ 2)) ≠ 0 := by positivity
    have hpb : (∏ i, (1 + (b i) ^ 2 * t ^ 2)) ≠ 0 := by positivity
    field_simp
    simp [mul_comm]
  have hs : (∑ i, (r i - 1)) =
      ∑ i, ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [r]
    have hd : 1 + (a i) ^ 2 * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left (inverse_product_support r hr) (sectionKernel_pos a t).le
  rwa [he, hs] at h

/-- Strict support is proved pointwise, avoiding an unproved Hessian/integral interchange. -/
theorem sectionKernel_support_strict {n : ℕ} (a b : Fin n → ℝ) (t : ℝ)
    (ht : 0 < t) (hne : ∃ i, (b i) ^ 2 ≠ (a i) ^ 2) :
    sectionKernel a t *
        (1 - ∑ i, ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2)) <
      sectionKernel b t := by
  classical
  let r := fun i : Fin n => (1 + (b i) ^ 2 * t ^ 2) / (1 + (a i) ^ 2 * t ^ 2)
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
  have hnr : ∃ i, r i ≠ 1 := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    intro hri
    have hd : 1 + (a i) ^ 2 * t ^ 2 ≠ 0 := by positivity
    have heq : 1 + (b i) ^ 2 * t ^ 2 = 1 + (a i) ^ 2 * t ^ 2 :=
      (div_eq_one_iff_eq hd).mp hri
    have hm : ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp hm with hh | hh
    · exact hi (by linarith)
    · exact (pow_ne_zero 2 ht.ne') hh
  have he : sectionKernel a t * (∏ i, r i)⁻¹ = sectionKernel b t := by
    dsimp [r, sectionKernel]
    simp only [Finset.prod_div_distrib, Finset.prod_inv_distrib]
    have hpa : (∏ i, (1 + (a i) ^ 2 * t ^ 2)) ≠ 0 := by positivity
    have hpb : (∏ i, (1 + (b i) ^ 2 * t ^ 2)) ≠ 0 := by positivity
    field_simp
    simp [mul_comm]
  have hs : (∑ i, (r i - 1)) =
      ∑ i, ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [r]
    have hd : 1 + (a i) ^ 2 * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h := mul_lt_mul_of_pos_left (inverse_product_support_strict r hr hnr)
    (sectionKernel_pos a t)
  rwa [he, hs] at h

#print axioms inverse_product_support
#print axioms inverse_product_support_strict
#print axioms sectionKernel_support
#print axioms sectionKernel_support_strict

end SectionProof

