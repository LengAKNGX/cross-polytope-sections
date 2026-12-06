module

public import SectionProof.EulerIdentity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem admissible_neg {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    Admissible (fun i => -a i) := by
  constructor
  · simp only [Finset.sum_neg_distrib, ha.1, neg_zero]
  · simpa only [neg_sq] using ha.2

theorem sectionIntegral_neg {n : ℕ} (a : Fin n → ℝ) :
    sectionIntegral (fun i => -a i) = sectionIntegral a := by
  unfold sectionIntegral
  simp only [neg_sq]

noncomputable def stationaryProfile {n : ℕ} (a : Fin n → ℝ) (c : ℝ) : ℝ :=
  c * ((∫ t in Ioi (0 : ℝ), t ^ 2 * sectionKernel a t / (1 + c ^ 2 * t ^ 2)) -
    sectionIntegral a / 2)

theorem stationaryProfile_coordinate {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) (i : Fin n) :
    stationaryProfile a (a i) =
      -(sectionGradient a i - diagonalForm (sectionGradient a) a) * a i := by
  rw [sectionGradient_euler a ha]
  unfold stationaryProfile sectionGradient sectionWeight
  ring

theorem maximal_stationaryProfile_constant {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) :
    ∀ i j, stationaryProfile a (a i) = stationaryProfile a (a j) := by
  intro i j
  rw [stationaryProfile_coordinate a ha i, stationaryProfile_coordinate a ha j]
  have hh := maximal_gradient_stationarity a ha hmax i j
  linarith

/-- The common profile level is strictly positive after orienting the exceptional coordinate negative. -/
theorem maximal_positive_profile_level {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (htop : ∀ i, i ≠ k → (a i) ^ 2 < (a k) ^ 2) (hak : a k < 0) :
    (∀ i, i ≠ k → 0 < a i) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ i, stationaryProfile a (a i) = C) := by
  have hsign := (maximal_unique_top_opposite_signs a ha hmax k htop).2
  have hp : ∀ i, i ≠ k → 0 < a i := by
    intro i hik
    have hh := hsign i hik
    rcases mul_neg_iff.mp hh with h | h
    · exact h.1
    · exact False.elim ((not_lt_of_gt hak) h.2)
  have hwt : ∀ i, i ≠ k → sectionGradient a i < sectionGradient a k :=
    fun i hik => (sectionGradient_lt_iff a ha i k).2 (htop i hik)
  have hL := diagonalForm_lt_unique_top (sectionGradient a) a ha k hwt
  have hC : 0 < stationaryProfile a (a k) := by
    rw [stationaryProfile_coordinate a ha k]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr hL)) hak
  exact ⟨hp, stationaryProfile a (a k), hC, fun i =>
    maximal_stationaryProfile_constant a ha hmax i k⟩

#print axioms maximal_stationaryProfile_constant
#print axioms maximal_positive_profile_level

end SectionProof

