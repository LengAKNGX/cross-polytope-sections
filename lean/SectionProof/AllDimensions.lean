module

public import SectionProof.FiniteScalarBounds

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

/-- The complete original integral inequality, in every dimension n>=2. -/
theorem sectionMaximumConjecture_proved : SectionMaximumConjecture := by
  intro n hn a ha
  by_cases hn2 : n = 2
  · subst n
    simpa using (dimension_two a ha).le
  · by_cases hlarge : 11 ≤ n
    · rw [ite_eq_right (by omega : ¬n < 6)]
      exact sectionMaximum_large_dimension n hlarge a ha
    · exact sectionMaximum_finite_dimension n (by omega) (by omega) a ha

/-- The two-coordinate candidate really belongs to the original constraint set. -/
theorem twoCoordinate_admissible (n : ℕ) (hn : 2 ≤ n) : Admissible (twoCoordinate n) := by
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j ≠ k := by intro h; have hh := congrArg Fin.val h; simp [j, k] at hh
  have hj : twoCoordinate n j = (Real.sqrt 2)⁻¹ := by simp [twoCoordinate, j]
  have hk : twoCoordinate n k = -(Real.sqrt 2)⁻¹ := by simp [twoCoordinate, k]
  have hrest : ∀ i, i ≠ k → i ≠ j → twoCoordinate n i = 0 := by
    intro i hik hij
    have h0 : i.val ≠ 0 := fun h => hij (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hik (Fin.ext h)
    simp [twoCoordinate, h0, h1]
  have hc : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  constructor
  · rw [sum_with_two_exceptions _ j k hjk 0 hrest, hj, hk]
    ring
  · rw [sum_with_two_exceptions (fun i => (twoCoordinate n i) ^ 2) j k hjk 0
      (fun i hik hij => by rw [hrest i hik hij]; norm_num), hj, hk, neg_sq, hc]
    ring

/-- Every nonnegative-parameter normal form is an admissible vector. -/
theorem singleParameterVector_admissible (n : ℕ) (hn : 2 ≤ n) (j k : Fin n)
    (hjk : j ≠ k) (tau : ℝ) (htau : 1 ≤ tau) : Admissible (singleParameterVector n j k tau) := by
  have hj : rawParameterVector n j k tau j = tau := by simp [rawParameterVector, hjk]
  have hk : rawParameterVector n j k tau k = -(tau + ((n : ℝ) - 2)) := by simp [rawParameterVector]
  have hr : ∀ i, i ≠ k → i ≠ j → rawParameterVector n j k tau i = 1 := by
    intro i hik hij; simp [rawParameterVector, hik, hij]
  have hz : (∑ i, rawParameterVector n j k tau i) = 0 := by
    rw [sum_with_two_exceptions _ j k hjk 1 hr, hj, hk]
    ring
  have hnorm : squaredNorm (rawParameterVector n j k tau) = normalDenominator n tau := by
    unfold squaredNorm
    rw [sum_with_two_exceptions (fun i => (rawParameterVector n j k tau i) ^ 2) j k hjk 1
      (fun i hik hij => by rw [hr i hik hij]; norm_num), hj, hk, neg_sq]
    unfold normalDenominator
    ring
  rw [singleParameterVector_scaling]
  exact normalize_admissible _ hz _ (normalDenominator_pos n hn tau htau) hnorm

theorem oneLarge_admissible (n : ℕ) (hn : 2 ≤ n) : Admissible (oneLarge n) := by
  obtain ⟨j, k, hjk, heq⟩ := oneLarge_singleParameter n hn
  rw [← heq]
  exact singleParameterVector_admissible n hn j k hjk 1 (by norm_num)

/-- The proposed candidate attains the global maximum; the upper bound is not merely formal. -/
theorem sectionMaximum_attained (n : ℕ) (hn : 2 ≤ n) :
    Admissible (if n < 6 then twoCoordinate n else oneLarge n) ∧
      ∀ a : Fin n → ℝ, Admissible a → sectionIntegral a ≤
        sectionIntegral (if n < 6 then twoCoordinate n else oneLarge n) := by
  constructor
  · split_ifs
    · exact twoCoordinate_admissible n hn
    · exact oneLarge_admissible n hn
  · exact sectionMaximumConjecture_proved n hn

#print axioms sectionMaximumConjecture_proved
#print axioms sectionMaximum_attained

end SectionProof
