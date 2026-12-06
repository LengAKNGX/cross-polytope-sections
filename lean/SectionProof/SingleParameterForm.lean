module

public import SectionProof.NoRepeatedLarge

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def normalDenominator (n : ℕ) (tau : ℝ) : ℝ :=
  (tau + ((n : ℝ) - 2)) ^ 2 + tau ^ 2 + ((n : ℝ) - 2)
noncomputable def singleParameterVector (n : ℕ) (j k : Fin n) (tau : ℝ) (i : Fin n) : ℝ :=
  if i = k then -(tau + ((n : ℝ) - 2)) / Real.sqrt (normalDenominator n tau)
  else if i = j then tau / Real.sqrt (normalDenominator n tau)
  else 1 / Real.sqrt (normalDenominator n tau)

theorem sum_with_two_exceptions {n : ℕ} (v : Fin n → ℝ) (j k : Fin n) (hjk : j ≠ k)
    (r : ℝ) (hrest : ∀ i, i ≠ k → i ≠ j → v i = r) :
    (∑ i, v i) = v k + v j + ((n : ℝ) - 2) * r := by
  classical
  have hid (i : Fin n) : v i = r + (if i = k then v k - r else 0) +
      (if i = j then v j - r else 0) := by
    by_cases hik : i = k
    · subst i; simp [hjk.symm]
    · by_cases hij : i = j
      · subst i; simp [hjk]
      · rw [hrest i hik hij]; simp [hik, hij]
  calc
    (∑ i, v i) = ∑ i, (r + (if i = k then v k - r else 0) +
        (if i = j then v j - r else 0)) := Finset.sum_congr rfl (fun i _ => hid i)
    _ = (n : ℝ) * r + (v k - r) + (v j - r) := by
      simp [Finset.sum_add_distrib]
    _ = _ := by ring

theorem normalDenominator_pos (n : ℕ) (hn : 2 ≤ n) (tau : ℝ) (htau : 1 ≤ tau) :
    0 < normalDenominator n tau := by
  have hnn : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ (n : ℝ) - 2 := by linarith
  unfold normalDenominator
  nlinarith [sq_nonneg (tau + ((n : ℝ) - 2)), sq_nonneg (tau - 1)]

/-- The full-support extremizer is exactly a single-parameter vector, up to its two marked indices. -/
theorem maximal_single_parameter_form {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (hak : a k < 0) (hpos : ∀ i, i ≠ k → 0 < a i) :
    ∃ j : Fin n, ∃ tau : ℝ, j ≠ k ∧ 1 ≤ tau ∧ a = singleParameterVector n j k tau := by
  classical
  obtain ⟨j, r, s, hjk, hr, hrs, hj, hrest⟩ := maximal_one_large_positive a ha hmax k hak hpos
  have hsum := sum_with_two_exceptions a j k hjk r hrest
  rw [ha.1, hj] at hsum
  have hneg : a k = -(((n : ℝ) - 2) * r + s) := by linarith
  have hnorm := sum_with_two_exceptions (fun i => (a i) ^ 2) j k hjk (r ^ 2)
    (fun i hik hij => by rw [hrest i hik hij])
  rw [ha.2, hneg, hj, neg_sq] at hnorm
  let tau := s / r
  have htau : 1 ≤ tau := (le_div_iff₀ hr).2 (by simpa using hrs)
  have hs : s = tau * r := by dsimp [tau]; field_simp
  have hunit : r ^ 2 * normalDenominator n tau = 1 := by
    calc
      _ = (((n : ℝ) - 2) * r + s) ^ 2 + s ^ 2 + ((n : ℝ) - 2) * r ^ 2 := by
        rw [hs]
        unfold normalDenominator
        ring
      _ = 1 := hnorm.symm
  have hD := normalDenominator_pos n hn tau htau
  have hsqrt : 0 < Real.sqrt (normalDenominator n tau) := Real.sqrt_pos.2 hD
  have hrootSq : (r * Real.sqrt (normalDenominator n tau)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt hD.le]
    exact hunit
  have hroot : r * Real.sqrt (normalDenominator n tau) = 1 := by
    nlinarith [mul_pos hr hsqrt]
  have hrform : r = 1 / Real.sqrt (normalDenominator n tau) := (eq_div_iff hsqrt.ne').2 hroot
  refine ⟨j, tau, hjk, htau, ?_⟩
  funext i
  by_cases hik : i = k
  · subst i
    simp only [singleParameterVector, ite_true]
    rw [hneg, hs, hrform]
    ring
  · by_cases hij : i = j
    · subst i
      simp only [singleParameterVector, ite_eq_right hjk, ite_true]
      rw [hj, hs, hrform]
      ring
    · simp only [singleParameterVector, ite_eq_right hik, ite_eq_right hij]
      rw [hrest i hik hij, hrform]

/-- Both structure reductions are now connected to a genuinely existing maximum. -/
theorem exists_single_parameter_maximizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : Fin n → ℝ, Admissible a ∧
      (∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) ∧
      (sectionIntegral a = sectionIntegral (twoCoordinate n) ∨
        ∃ j k : Fin n, ∃ tau : ℝ, j ≠ k ∧ 1 ≤ tau ∧ a = singleParameterVector n j k tau) := by
  obtain ⟨a, ha, hmax, hcases⟩ := exists_reduced_maximizer n hn
  refine ⟨a, ha, hmax, ?_⟩
  rcases hcases with hpair | ⟨k, hak, hnz, hpos, hC⟩
  · exact Or.inl hpair
  · obtain ⟨j, tau, hjk, htau, hform⟩ := maximal_single_parameter_form hn a ha hmax k hak hpos
    exact Or.inr ⟨j, k, tau, hjk, htau, hform⟩

#print axioms maximal_single_parameter_form
#print axioms exists_single_parameter_maximizer

end SectionProof

