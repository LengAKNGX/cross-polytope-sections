module

public import SectionProof.PairVariation

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem normalize_admissible {n : ℕ} (b : Fin n → ℝ) (hz : (∑ i, b i) = 0)
    (N : ℝ) (hN : 0 < N) (hnorm : squaredNorm b = N) :
    Admissible (fun i => (Real.sqrt N)⁻¹ * b i) := by
  constructor
  · change (∑ i, (Real.sqrt N)⁻¹ * b i) = 0
    rw [← Finset.mul_sum, hz, mul_zero]
  · change (∑ i, ((Real.sqrt N)⁻¹ * b i) ^ 2) = 1
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    change (Real.sqrt N)⁻¹ ^ 2 * squaredNorm b = 1
    rw [hnorm, inv_pow, Real.sq_sqrt hN.le]
    exact inv_mul_cancel₀ hN.ne'

/-- An actual global maximum forces the profile derivative nonnegative
at any repeated positive coordinate. -/
theorem repeated_coordinate_profileDerivative_nonneg {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (i j : Fin n) (hij : i ≠ j) (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (hak : a k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hi : a i = s) (hj : a j = s) : 0 ≤ profileDerivative a s := by
  have hscaled (e : ℝ) (_he : 0 < e) : Real.sqrt (1 + 2 * e ^ 2) *
      (sectionIntegral a - 2 * e ^ 2 * (∫ t in Ioi (0 : ℝ), profileIntegrand1 a s t) -
        e ^ 4 * (∫ t in Ioi (0 : ℝ), pairCorrection a s t)) ≤ sectionIntegral a := by
    let b := pairPerturb a i j e
    let N : ℝ := 1 + 2 * e ^ 2
    have hN : 0 < N := by dsimp [N]; positivity
    have hb : Admissible (fun r => (Real.sqrt N)⁻¹ * b r) := normalize_admissible b
      (pairPerturb_sum a ha i j e) N hN (pairPerturb_norm a ha i j hij (hi.trans hj.symm) e)
    have hm := hmax _ hb
    rw [sectionIntegral_scaling b (Real.sqrt N)⁻¹ (by positivity), inv_inv] at hm
    have hl := sectionIntegral_pair_lower a ha i j hij k hki hkj hak s hs hi hj e
    exact (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg N)).trans hm
  have hh := normalized_pair_scalar_necessary (sectionIntegral a)
    (∫ t in Ioi (0 : ℝ), profileIntegrand1 a s t)
    (∫ t in Ioi (0 : ℝ), pairCorrection a s t) hscaled
  unfold profileDerivative
  linarith

theorem maximal_two_values_large_unique {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (hak : a k < 0) (hpos : ∀ i, i ≠ k → 0 < a i) :
    ∃ r s : ℝ, 0 < r ∧ r ≤ s ∧ (∀ i, i ≠ k → a i = r ∨ a i = s) ∧
      (r < s → ∀ i j, i ≠ k → j ≠ k → a i = s → a j = s → i = j) := by
  obtain ⟨r, s, hr, hrs, hvalues, hderiv⟩ := maximal_positive_two_values a ha hmax k hak hpos
  refine ⟨r, s, hr, hrs, hvalues, ?_⟩
  intro hstrict i j hik hjk hi hj
  by_contra hij
  have hn := repeated_coordinate_profileDerivative_nonneg a ha hmax i j hij k hik.symm hjk.symm
    hak.ne s (hr.trans hstrict) hi hj
  exact not_lt_of_ge hn (hderiv hstrict)

/-- Complete second structure reduction: all but at most one positive coordinate are equal. -/
theorem maximal_one_large_positive {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (hak : a k < 0) (hpos : ∀ i, i ≠ k → 0 < a i) :
    ∃ j : Fin n, ∃ r s : ℝ, j ≠ k ∧ 0 < r ∧ r ≤ s ∧ a j = s ∧
      ∀ i, i ≠ k → i ≠ j → a i = r := by
  classical
  obtain ⟨r, s, hr, hrs, hvalues, huniq⟩ := maximal_two_values_large_unique a ha hmax k hak hpos
  have hex : ∃ j : Fin n, j ≠ k := by
    obtain ⟨i, j, hij, hi, hj⟩ := admissible_has_two_nonzero a ha
    by_cases hik : i = k
    · exact ⟨j, fun h => hij (hik.trans h.symm)⟩
    · exact ⟨i, hik⟩
  by_cases hlarge : ∃ j : Fin n, j ≠ k ∧ a j = s
  · obtain ⟨j, hjk, hj⟩ := hlarge
    refine ⟨j, r, s, hjk, hr, hrs, hj, ?_⟩
    intro i hik hij
    rcases hvalues i hik with hi | hi
    · exact hi
    · by_cases hstrict : r < s
      · exact False.elim (hij (huniq hstrict i j hik hjk hi hj))
      · have hrsEq : r = s := le_antisymm hrs (le_of_not_gt hstrict)
        exact hi.trans hrsEq.symm
  · obtain ⟨j, hjk⟩ := hex
    have hall : ∀ i, i ≠ k → a i = r := by
      intro i hik
      rcases hvalues i hik with hi | hi
      · exact hi
      · exact False.elim (hlarge ⟨i, hik, hi⟩)
    exact ⟨j, r, r, hjk, hr, le_rfl, hall j hjk, fun i hik _ => hall i hik⟩

#print axioms repeated_coordinate_profileDerivative_nonneg
#print axioms maximal_one_large_positive

end SectionProof

