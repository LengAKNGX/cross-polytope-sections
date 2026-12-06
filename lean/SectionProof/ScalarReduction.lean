module

public import SectionProof.SingleParameterForm

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def rawParameterVector (n : ℕ) (j k : Fin n) (tau : ℝ) (i : Fin n) : ℝ :=
  if i = k then -(tau + ((n : ℝ) - 2)) else if i = j then tau else 1

noncomputable def scalarSectionIntegral (m : ℕ) (tau : ℝ) : ℝ :=
  Real.sqrt ((tau + (m : ℝ)) ^ 2 + tau ^ 2 + m) *
    ∫ t in Ioi (0 : ℝ), (1 + (tau + (m : ℝ)) ^ 2 * t ^ 2)⁻¹ *
      (1 + tau ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ m

theorem singleParameterVector_scaling (n : ℕ) (j k : Fin n) (tau : ℝ) :
    singleParameterVector n j k tau =
      fun i => (Real.sqrt (normalDenominator n tau))⁻¹ * rawParameterVector n j k tau i := by
  classical
  funext i
  unfold singleParameterVector rawParameterVector
  split_ifs <;> ring

theorem rawParameterVector_kernel {n : ℕ} (j k : Fin n) (hjk : j ≠ k) (tau t : ℝ) :
    sectionKernel (rawParameterVector n j k tau) t =
      (1 + (tau + ((n : ℝ) - 2)) ^ 2 * t ^ 2)⁻¹ *
      (1 + tau ^ 2 * t ^ 2)⁻¹ * ((1 + t ^ 2)⁻¹) ^ (n - 2) := by
  classical
  have hcard1 : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by simp
  have hcard2 : ((Finset.univ.erase j).erase k : Finset (Fin n)).card = n - 2 := by
    rw [Finset.card_erase_of_mem (by simp [hjk.symm]), hcard1]
    omega
  have hrest : (∏ r ∈ (Finset.univ.erase j).erase k,
      (1 + (rawParameterVector n j k tau r) ^ 2 * t ^ 2)⁻¹) = ((1 + t ^ 2)⁻¹) ^ (n - 2) := by
    calc
      _ = ∏ r ∈ (Finset.univ.erase j).erase k, (1 + t ^ 2)⁻¹ := by
        apply Finset.prod_congr rfl
        intro r hr
        have hrk := Finset.ne_of_mem_erase hr
        have hrj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        simp [rawParameterVector, hrk, hrj]
      _ = _ := by rw [Finset.prod_const, hcard2]
  rw [sectionKernel_pair_decomposition (rawParameterVector n j k tau) j k hjk, hrest]
  have hjval : rawParameterVector n j k tau j = tau := by simp [rawParameterVector, hjk]
  have hkval : rawParameterVector n j k tau k = -(tau + ((n : ℝ) - 2)) := by simp [rawParameterVector]
  rw [hjval, hkval, neg_sq]
  ring

/-- Equality with the actual scalar improper integral, not just a formal vector parametrization. -/
theorem singleParameterVector_integral {n : ℕ} (hn : 2 ≤ n) (j k : Fin n) (hjk : j ≠ k)
    (tau : ℝ) (htau : 1 ≤ tau) :
    sectionIntegral (singleParameterVector n j k tau) = scalarSectionIntegral (n - 2) tau := by
  have hD := normalDenominator_pos n hn tau htau
  have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  rw [singleParameterVector_scaling, sectionIntegral_scaling _ _ (by positivity), inv_inv]
  change Real.sqrt (normalDenominator n tau) *
      (∫ t in Ioi (0 : ℝ), sectionKernel (rawParameterVector n j k tau) t) = _
  simp_rw [rawParameterVector_kernel j k hjk]
  simp only [scalarSectionIntegral, hm, normalDenominator]

/-- Exact reduction of the original global maximum to the pair candidate or one real parameter. -/
theorem exists_maximizer_value_reduction (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : Fin n → ℝ, Admissible a ∧
      (∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) ∧
      (sectionIntegral a = sectionIntegral (twoCoordinate n) ∨
        ∃ tau : ℝ, 1 ≤ tau ∧ sectionIntegral a = scalarSectionIntegral (n - 2) tau) := by
  obtain ⟨a, ha, hmax, hcases⟩ := exists_single_parameter_maximizer n hn
  refine ⟨a, ha, hmax, ?_⟩
  rcases hcases with hpair | ⟨j, k, tau, hjk, htau, heq⟩
  · exact Or.inl hpair
  · exact Or.inr ⟨tau, htau, heq ▸ singleParameterVector_integral hn j k hjk tau htau⟩

/-- Only scalar bounds and the pair endpoint remain to bound every admissible high-dimensional vector. -/
theorem sectionIntegral_bound_of_scalar_bounds (n : ℕ) (hn : 2 ≤ n) (B : ℝ)
    (hpair : sectionIntegral (twoCoordinate n) ≤ B)
    (hscalar : ∀ tau : ℝ, 1 ≤ tau → scalarSectionIntegral (n - 2) tau ≤ B)
    (a : Fin n → ℝ) (ha : Admissible a) : sectionIntegral a ≤ B := by
  obtain ⟨amax, hamax, hmax, hcases⟩ := exists_maximizer_value_reduction n hn
  apply (hmax a ha).trans
  rcases hcases with hpairEq | ⟨tau, htau, htauEq⟩
  · rwa [hpairEq]
  · rw [htauEq]
    exact hscalar tau htau

#print axioms singleParameterVector_integral
#print axioms exists_maximizer_value_reduction
#print axioms sectionIntegral_bound_of_scalar_bounds

end SectionProof

