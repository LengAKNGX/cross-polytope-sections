module

public import SectionProof.FirstReduction

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace SectionProof

/-- A strict supporting diagonal form at a point of the zero-sum unit sphere.
This definition makes no differentiability or integral assumptions. -/
structure StrictSquareSupport {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (a w : Fin n → ℝ) : Prop where
  lower : ∀ b, Admissible b →
    F a + diagonalForm w b - diagonalForm w a ≤ F b
  strictLower : ∀ b, Admissible b → (∃ i, (b i) ^ 2 ≠ (a i) ^ 2) →
    F a + diagonalForm w b - diagonalForm w a < F b
  strictOrder : ∀ i j, (a i) ^ 2 < (a j) ^ 2 → w i < w j
  equalOrder : ∀ i j, (a i) ^ 2 = (a j) ^ 2 → w i = w j

theorem supported_maximum_quadratic_bound {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {a w : Fin n → ℝ} (hs : StrictSquareSupport F a w)
    (hm : ∀ b, Admissible b → F b ≤ F a) :
    ∀ b, Admissible b → diagonalForm w b ≤ diagonalForm w a := by
  intro b hb
  linarith [hs.lower b hb, hm b hb]

theorem supported_maximum_tie_squares {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {a w : Fin n → ℝ} (hs : StrictSquareSupport F a w)
    (hm : ∀ b, Admissible b → F b ≤ F a)
    (b : Fin n → ℝ) (hb : Admissible b)
    (ht : diagonalForm w b = diagonalForm w a) :
    ∀ i, (b i) ^ 2 = (a i) ^ 2 := by
  by_contra h
  have hd : ∃ i, (b i) ^ 2 ≠ (a i) ^ 2 := by simpa using h
  have hh := hs.strictLower b hb hd
  linarith [hm b hb]

/-- The sign dichotomy is a consequence of strict support, rather than of a
particular formula for the original section integral. -/
theorem strict_support_maximizer_dichotomy {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {a w : Fin n → ℝ} (ha : Admissible a) (hs : StrictSquareSupport F a w)
    (hm : ∀ b, Admissible b → F b ≤ F a) :
    (∃ i j, i ≠ j ∧ (a i) ^ 2 = 1 / 2 ∧ (a j) ^ 2 = 1 / 2 ∧
      (∀ k, k ≠ i → k ≠ j → a k = 0)) ∨
    (∃ k, (∀ i, a i ≠ 0) ∧ (∀ i, i ≠ k → a i * a k < 0)) := by
  classical
  have hbound := supported_maximum_quadratic_bound hs hm
  obtain ⟨r, hr⟩ := admissible_has_nonzero a ha
  obtain ⟨k, _, htop⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => (a i) ^ 2) ⟨r, Finset.mem_univ r⟩
  have ht : ∀ i, (a i) ^ 2 ≤ (a k) ^ 2 := fun i => htop i (Finset.mem_univ i)
  by_cases hrep : ∃ j, j ≠ k ∧ (a j) ^ 2 = (a k) ^ 2
  · obtain ⟨j, hjk, heq⟩ := hrep
    have hkj : k ≠ j := hjk.symm
    have hw : w k = w j := hs.equalOrder k j heq.symm
    have hwt : ∀ i, w i ≤ w k := by
      intro i
      rcases lt_or_eq_of_le (ht i) with hi | hi
      · exact (hs.strictOrder i k hi).le
      · exact (hs.equalOrder i k hi).le
    have hL : diagonalForm w a = w k := by
      have hp := pair_rayleigh_bound w a ha hbound k j hkj
      have hu := diagonalForm_le_top w a ha k hwt
      linarith
    let c : ℝ := (Real.sqrt 2)⁻¹
    have hc : c ^ 2 = 1 / 2 := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hb : Admissible (signedPair k j c) := by
      constructor
      · exact signedPair_sum k j c
      · change squaredNorm (signedPair k j c) = 1
        rw [signedPair_norm k j hkj, hc]
        norm_num
    have hbform : diagonalForm w (signedPair k j c) = diagonalForm w a := by
      rw [signedPair_form w k j hkj, hc, hL, hw]
      ring
    have hsq := supported_maximum_tie_squares hs hm _ hb hbform
    have hsk := hsq k
    have hsj := hsq j
    rw [signedPair_sq k j hkj] at hsk hsj
    simp only [ite_true, ite_eq_right hkj, ite_eq_right hjk,
      hc, add_zero, zero_add] at hsk hsj
    refine Or.inl ⟨k, j, hkj, hsk.symm, hsj.symm, ?_⟩
    intro i hik hij
    have hsi := hsq i
    rw [signedPair_sq k j hkj] at hsi
    simp only [ite_eq_right hik, ite_eq_right hij, add_zero] at hsi
    nlinarith [sq_nonneg (a i)]
  · have hu : ∀ i, i ≠ k → (a i) ^ 2 < (a k) ^ 2 := by
      intro i hik
      exact lt_of_le_of_ne (ht i) (by intro h; exact hrep ⟨i, hik, h⟩)
    have hwt : ∀ i, i ≠ k → w i < w k := fun i hik => hs.strictOrder i k (hu i hik)
    let L := diagonalForm w a
    have hLtop : L < w k := diagonalForm_lt_unique_top w a ha k hwt
    have hLother : ∀ i, i ≠ k → w i < L := by
      intro i hik
      have hp := pair_rayleigh_bound w a ha hbound k i hik.symm
      linarith
    have hak : a k ≠ 0 := by
      by_cases hrk : r = k
      · simpa [hrk] using hr
      · intro hk
        have hh := hu r hrk
        rw [hk] at hh
        nlinarith [sq_nonneg (a r)]
    have hstat := quadratic_stationarity w a ha hbound
    have hsign : ∀ i, i ≠ k → a i * a k < 0 := by
      intro i hik
      have he : (w i - L) * (a i * a k) = (w k - L) * (a k) ^ 2 := by
        calc
          _ = ((w i - L) * a i) * a k := by ring
          _ = ((w k - L) * a k) * a k := by rw [hstat i k]
          _ = _ := by ring
      have hp : 0 < (w i - L) * (a i * a k) := by
        rw [he]
        exact mul_pos (sub_pos.mpr hLtop) (sq_pos_of_ne_zero hak)
      have hn : w i - L < 0 := sub_neg.mpr (hLother i hik)
      rcases mul_pos_iff.mp hp with h | h
      · exact False.elim ((not_lt_of_gt hn) h.1)
      · exact h.2
    refine Or.inr ⟨k, ?_, hsign⟩
    intro i
    by_cases hik : i = k
    · simpa [hik] using hak
    · intro hz
      have hh := hsign i hik
      rw [hz, zero_mul] at hh
      exact lt_irrefl 0 hh

theorem sectionIntegral_strictSquareSupport {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) : StrictSquareSupport sectionIntegral a (sectionGradient a) := by
  have hid (b : Fin n → ℝ) :
      (∑ i, sectionGradient a i * ((b i) ^ 2 - (a i) ^ 2)) =
        diagonalForm (sectionGradient a) b - diagonalForm (sectionGradient a) a := by
    simp [diagonalForm, mul_sub, Finset.sum_sub_distrib]
  constructor
  · intro b hb
    have h := sectionIntegral_support a b ha hb
    rw [hid] at h
    linarith
  · intro b hb hd
    have h := sectionIntegral_support_strict a b ha hb hd
    rw [hid] at h
    linarith
  · intro i j hij
    exact (sectionGradient_lt_iff a ha i j).2 hij
  · exact sectionGradient_eq_of_sq_eq a

/-- Re-obtain the original first reduction through the generic theorem. -/
theorem sectionIntegral_dichotomy_via_abstract_support {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a)
    (hm : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) :
    (∃ i j, i ≠ j ∧ (a i) ^ 2 = 1 / 2 ∧ (a j) ^ 2 = 1 / 2 ∧
      (∀ k, k ≠ i → k ≠ j → a k = 0)) ∨
    (∃ k, (∀ i, a i ≠ 0) ∧ (∀ i, i ≠ k → a i * a k < 0)) :=
  strict_support_maximizer_dichotomy ha (sectionIntegral_strictSquareSupport a ha) hm

noncomputable def fourthPowerSum {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i, (a i) ^ 4

theorem fourthPower_support_identity {n : ℕ} (a b : Fin n → ℝ) :
    fourthPowerSum b -
      (fourthPowerSum a + diagonalForm (fun i => 2 * (a i) ^ 2) b -
        diagonalForm (fun i => 2 * (a i) ^ 2) a) =
      ∑ i, ((b i) ^ 2 - (a i) ^ 2) ^ 2 := by
  unfold fourthPowerSum diagonalForm
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A non-integral example. Its extremal problem is established prior work;
this theorem tests the scope of the abstract mechanism, not novelty. -/
theorem fourthPowerSum_strictSquareSupport {n : ℕ} (a : Fin n → ℝ) :
    StrictSquareSupport fourthPowerSum a (fun i => 2 * (a i) ^ 2) := by
  constructor
  · intro b hb
    have h := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => sq_nonneg ((b i) ^ 2 - (a i) ^ 2))
    rw [← fourthPower_support_identity a b] at h
    linarith
  · intro b hb hd
    obtain ⟨i, hi⟩ := hd
    have hp : 0 < ((b i) ^ 2 - (a i) ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
    have hs : ((b i) ^ 2 - (a i) ^ 2) ^ 2 ≤
        ∑ j, ((b j) ^ 2 - (a j) ^ 2) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((b j) ^ 2 - (a j) ^ 2))
        (Finset.mem_univ i)
    have hh := hp.trans_le hs
    rw [← fourthPower_support_identity a b] at hh
    linarith
  · intro i j hij
    nlinarith
  · intro i j hij
    rw [hij]

#print axioms strict_support_maximizer_dichotomy
#print axioms sectionIntegral_dichotomy_via_abstract_support
#print axioms fourthPowerSum_strictSquareSupport

end SectionProof
