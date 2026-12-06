module

public import SectionProof.ProfileConcavity
public import SectionProof.ReducedMaximizer

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem positive_le_exception_magnitude {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (k : Fin n) (hpos : ∀ i, i ≠ k → 0 < a i) (i : Fin n) (hik : i ≠ k) :
    a i ≤ -a k := by
  classical
  have hsum : (∑ j ∈ Finset.univ.erase k, a j) + a k = 0 := by
    rw [Finset.sum_erase_add Finset.univ a (Finset.mem_univ k)]
    exact ha.1
  have hh := Finset.single_le_sum (s := Finset.univ.erase k) (a := i)
    (fun j hj => (hpos j (Finset.ne_of_mem_erase hj)).le) (by simp [hik])
  linarith

/-- Positive coordinates of any oriented maximizer have at most two values. -/
theorem maximal_positive_two_values {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (hak : a k < 0) (hpos : ∀ i, i ≠ k → 0 < a i) :
    ∃ r s : ℝ, 0 < r ∧ r ≤ s ∧
      (∀ i, i ≠ k → a i = r ∨ a i = s) ∧
      (r < s → profileDerivative a s < 0) := by
  classical
  obtain ⟨j, l, hjl, hj, hl⟩ := admissible_has_two_nonzero a ha
  have hne : (Finset.univ.erase k : Finset (Fin n)).Nonempty := by
    by_cases hjk : j = k
    · exact ⟨l, by simp [show l ≠ k from fun h => hjl (hjk.trans h.symm)]⟩
    · exact ⟨j, by simp [hjk]⟩
  obtain ⟨imax, himax, hupper⟩ := Finset.exists_max_image (Finset.univ.erase k) a hne
  obtain ⟨imin, himin, hlower⟩ := Finset.exists_min_image (Finset.univ.erase k) a hne
  have himaxk : imax ≠ k := Finset.ne_of_mem_erase himax
  have himink : imin ≠ k := Finset.ne_of_mem_erase himin
  have hs : 0 < a imax := hpos imax himaxk
  have hr : 0 < a imin := hpos imin himink
  have hrs : a imin ≤ a imax := hlower imax himax
  have hsq : (a imax) ^ 2 ≤ (a k) ^ 2 := by
    have hh := positive_le_exception_magnitude a ha k hpos imax himaxk
    have hh2 := sq_le_sq₀ hs.le (neg_nonneg.mpr hak.le) |>.2 hh
    simpa only [neg_sq] using hh2
  have hf := strictConcaveOn_stationaryProfile a ha imax k himaxk (a imax) hs le_rfl hsq
  have hlevel := maximal_stationaryProfile_constant a ha hmax
  refine ⟨a imin, a imax, hr, hrs, ?_, ?_⟩
  · intro i hik
    have hi : i ∈ Finset.univ.erase k := by simp [hik]
    have hlo := hlower i hi
    have hhi := hupper i hi
    by_cases hei : a i = a imin
    · exact Or.inl hei
    · by_cases hes : a i = a imax
      · exact Or.inr hes
      · have hrsi : a imin < a i := lt_of_le_of_ne hlo (Ne.symm hei)
        have hist : a i < a imax := lt_of_le_of_ne hhi hes
        exact False.elim (strictConcave_no_three_equal hf (a imin) (a i) (a imax)
          ⟨hr, hrs⟩ ⟨hs, le_rfl⟩ hrsi hist (hlevel imin i) (hlevel i imax))
  · intro hstrict
    exact stationaryProfile_larger_root_deriv_neg a ha imax k himaxk (a imax) hs le_rfl hsq
      (a imin) hr hstrict (hlevel imin imax)

/-- First reduction strengthened by the actual two-value theorem. -/
theorem exists_two_value_maximizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : Fin n → ℝ, Admissible a ∧
      (∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) ∧
      (sectionIntegral a = sectionIntegral (twoCoordinate n) ∨
        ∃ k, a k < 0 ∧ (∀ i, i ≠ k → 0 < a i) ∧
          ∃ r s : ℝ, 0 < r ∧ r ≤ s ∧ (∀ i, i ≠ k → a i = r ∨ a i = s) ∧
            (r < s → profileDerivative a s < 0)) := by
  obtain ⟨a, ha, hmax, hcases⟩ := exists_reduced_maximizer n hn
  refine ⟨a, ha, hmax, ?_⟩
  rcases hcases with hpair | ⟨k, hak, hnz, hpos, hC⟩
  · exact Or.inl hpair
  · exact Or.inr ⟨k, hak, hpos, maximal_positive_two_values a ha hmax k hak hpos⟩

#print axioms maximal_positive_two_values
#print axioms exists_two_value_maximizer

end SectionProof

