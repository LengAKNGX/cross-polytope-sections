module

public import SectionProof.QuadraticStationarity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def signedPair {n : ℕ} (i j : Fin n) (c : ℝ) (k : Fin n) : ℝ :=
  (if k = i then c else 0) - (if k = j then c else 0)

theorem signedPair_sum {n : ℕ} (i j : Fin n) (c : ℝ) :
    (∑ k, signedPair i j c k) = 0 := by
  classical
  simp [signedPair, Finset.sum_sub_distrib]

theorem signedPair_sq {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) (k : Fin n) :
    (signedPair i j c k) ^ 2 =
      (if k = i then c ^ 2 else 0) + (if k = j then c ^ 2 else 0) := by
  classical
  by_cases hki : k = i
  · subst k; simp [signedPair, hij]
  · by_cases hkj : k = j
    · subst k; simp [signedPair, hki]
    · simp [signedPair, hki, hkj]

theorem signedPair_norm {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    squaredNorm (signedPair i j c) = 2 * c ^ 2 := by
  classical
  unfold squaredNorm
  simp_rw [signedPair_sq i j hij]
  simp [Finset.sum_add_distrib]
  ring

theorem signedPair_form {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    diagonalForm w (signedPair i j c) = (w i + w j) * c ^ 2 := by
  classical
  unfold diagonalForm
  simp_rw [signedPair_sq i j hij, mul_add, mul_ite, mul_zero]
  simp [Finset.sum_add_distrib]
  ring

theorem pair_rayleigh_bound {n : ℕ} (w a : Fin n → ℝ) (_ha : Admissible a)
    (hbound : ∀ b : Fin n → ℝ, Admissible b → diagonalForm w b ≤ diagonalForm w a)
    (i j : Fin n) (hij : i ≠ j) : w i + w j ≤ 2 * diagonalForm w a := by
  have hh := homogeneous_quadratic_bound w _ hbound (signedPair i j 1) (signedPair_sum i j 1)
  rw [signedPair_form w i j hij, signedPair_norm i j hij] at hh
  nlinarith

theorem diagonalForm_le_top {n : ℕ} (w a : Fin n → ℝ) (ha : Admissible a)
    (k : Fin n) (htop : ∀ i, w i ≤ w k) : diagonalForm w a ≤ w k := by
  calc
    diagonalForm w a ≤ ∑ i, w k * (a i) ^ 2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (htop i) (sq_nonneg (a i)))
    _ = w k := by rw [← Finset.mul_sum, ha.2, mul_one]

theorem diagonalForm_lt_unique_top {n : ℕ} (w a : Fin n → ℝ) (ha : Admissible a)
    (k : Fin n) (htop : ∀ i, i ≠ k → w i < w k) : diagonalForm w a < w k := by
  classical
  obtain ⟨j, l, hjl, hj, hl⟩ := admissible_has_two_nonzero a ha
  have hex : ∃ i, i ≠ k ∧ a i ≠ 0 := by
    by_cases h : j = k
    · exact ⟨l, by intro hh; exact hjl (h.trans hh.symm), hl⟩
    · exact ⟨j, h, hj⟩
  obtain ⟨i, hik, hi⟩ := hex
  have hn : ∀ r ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (w k - w r) * (a r) ^ 2 := by
    intro r hr
    have hle : w r ≤ w k := by
      by_cases h : r = k
      · simp [h]
      · exact (htop r h).le
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (a r))
  have hs : 0 < ∑ r, (w k - w r) * (a r) ^ 2 := by
    have hp : 0 < (w k - w i) * (a i) ^ 2 :=
      mul_pos (sub_pos.mpr (htop i hik)) (sq_pos_of_ne_zero hi)
    exact hp.trans_le (Finset.single_le_sum hn (Finset.mem_univ i))
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  rw [ha.2, mul_one] at hs
  exact sub_pos.mp hs

theorem maximal_repeated_top_two_support {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (i j : Fin n) (hij : i ≠ j) (heq : (a i) ^ 2 = (a j) ^ 2)
    (htop : ∀ k, (a k) ^ 2 ≤ (a i) ^ 2) :
    (a i) ^ 2 = 1 / 2 ∧ (a j) ^ 2 = 1 / 2 ∧
      (∀ k, k ≠ i → k ≠ j → a k = 0) := by
  classical
  let w := sectionGradient a
  have hbound : ∀ b, Admissible b → diagonalForm w b ≤ diagonalForm w a :=
    fun b hb => maximal_gradient_quadratic_bound a ha hmax b hb
  have hw : w i = w j := sectionGradient_eq_of_sq_eq a i j heq
  have ht : ∀ k, w k ≤ w i := fun k => (sectionGradient_le_iff a ha k i).2 (htop k)
  have hL : diagonalForm w a = w i := by
    have hp := pair_rayleigh_bound w a ha hbound i j hij
    have hu := diagonalForm_le_top w a ha i ht
    linarith
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hb : Admissible (signedPair i j c) := by
    constructor
    · exact signedPair_sum i j c
    · change squaredNorm (signedPair i j c) = 1
      rw [signedPair_norm i j hij, hc]
      norm_num
  have hbform : diagonalForm w (signedPair i j c) = diagonalForm w a := by
    rw [signedPair_form w i j hij, hc, hL, hw]
    ring
  have hs := maximal_square_eq_of_gradient_tie a ha hmax _ hb hbform
  have hsi := hs i
  have hsj := hs j
  rw [signedPair_sq i j hij] at hsi hsj
  simp only [ite_true, ite_eq_right hij, ite_eq_right hij.symm, hc, add_zero, zero_add] at hsi hsj
  refine ⟨hsi.symm, hsj.symm, ?_⟩
  intro k hki hkj
  have hsk := hs k
  rw [signedPair_sq i j hij] at hsk
  simp only [ite_eq_right hki, ite_eq_right hkj, add_zero] at hsk
  nlinarith [sq_nonneg (a k)]

theorem maximal_unique_top_opposite_signs {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (htop : ∀ i, i ≠ k → (a i) ^ 2 < (a k) ^ 2) :
    (∀ i, a i ≠ 0) ∧ (∀ i, i ≠ k → a i * a k < 0) := by
  classical
  let w := sectionGradient a
  let L := diagonalForm w a
  have hbound : ∀ b, Admissible b → diagonalForm w b ≤ L :=
    fun b hb => maximal_gradient_quadratic_bound a ha hmax b hb
  have hwt : ∀ i, i ≠ k → w i < w k :=
    fun i hik => (sectionGradient_lt_iff a ha i k).2 (htop i hik)
  have hLtop : L < w k := diagonalForm_lt_unique_top w a ha k hwt
  have hLother : ∀ i, i ≠ k → w i < L := by
    intro i hik
    have hp := pair_rayleigh_bound w a ha hbound k i hik.symm
    linarith [hwt i hik]
  have hak : a k ≠ 0 := by
    obtain ⟨i, hi⟩ := admissible_has_nonzero a ha
    by_cases hik : i = k
    · simpa [hik] using hi
    · have hh := htop i hik
      intro hk
      rw [hk] at hh
      nlinarith [sq_nonneg (a i)]
  have hstat := maximal_gradient_stationarity a ha hmax
  have hsign : ∀ i, i ≠ k → a i * a k < 0 := by
    intro i hik
    have heq : (w i - L) * (a i * a k) = (w k - L) * (a k) ^ 2 := by
      calc
        _ = ((w i - L) * a i) * a k := by ring
        _ = ((w k - L) * a k) * a k := by rw [hstat i k]
        _ = _ := by ring
    have hp : 0 < (w i - L) * (a i * a k) := by
      rw [heq]
      exact mul_pos (sub_pos.mpr hLtop) (sq_pos_of_ne_zero hak)
    have hn : w i - L < 0 := sub_neg.mpr (hLother i hik)
    rcases mul_pos_iff.mp hp with h | h
    · exact False.elim ((not_lt_of_gt hn) h.1)
    · exact h.2
  refine ⟨?_, hsign⟩
  intro i
  by_cases hik : i = k
  · simpa [hik] using hak
  · intro hz
    have hh := hsign i hik
    rw [hz, zero_mul] at hh
    exact lt_irrefl 0 hh

#print axioms maximal_repeated_top_two_support
#print axioms maximal_unique_top_opposite_signs

/-- First complete structure reduction for a global maximizer of the original integral. -/
theorem maximal_structure_dichotomy {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) :
    (∃ i j, i ≠ j ∧ (a i) ^ 2 = 1 / 2 ∧ (a j) ^ 2 = 1 / 2 ∧
      (∀ k, k ≠ i → k ≠ j → a k = 0)) ∨
    (∃ k, (∀ i, a i ≠ 0) ∧ (∀ i, i ≠ k → a i * a k < 0)) := by
  classical
  obtain ⟨r, hr⟩ := admissible_has_nonzero a ha
  obtain ⟨k, _, htop⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => (a i) ^ 2) ⟨r, Finset.mem_univ r⟩
  have ht : ∀ i, (a i) ^ 2 ≤ (a k) ^ 2 := fun i => htop i (Finset.mem_univ i)
  by_cases hrep : ∃ j, j ≠ k ∧ (a j) ^ 2 = (a k) ^ 2
  · obtain ⟨j, hjk, heq⟩ := hrep
    obtain ⟨hk, hj, hs⟩ := maximal_repeated_top_two_support a ha hmax k j hjk.symm heq.symm ht
    exact Or.inl ⟨k, j, hjk.symm, hk, hj, hs⟩
  · have hu : ∀ i, i ≠ k → (a i) ^ 2 < (a k) ^ 2 := by
      intro i hik
      exact lt_of_le_of_ne (ht i) (by intro heq; exact hrep ⟨i, hik, heq⟩)
    exact Or.inr ⟨k, maximal_unique_top_opposite_signs a ha hmax k hu⟩

#print axioms maximal_structure_dichotomy

end SectionProof


