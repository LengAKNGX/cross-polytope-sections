module

public import SectionProof.StrictScalarBounds

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

def PairOrbit {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ a = signedPair i j (Real.sqrt 2)⁻¹

def RegularOrbit {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∃ j k : Fin n, j ≠ k ∧ (a = singleParameterVector n j k 1 ∨
    a = fun i => -singleParameterVector n j k 1 i)

def ExtremalOrbit {n : ℕ} (a : Fin n → ℝ) : Prop :=
  if n < 6 then PairOrbit a else RegularOrbit a

theorem pair_pattern_to_orbit {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j : Fin n) (hij : i ≠ j) (hi : (a i) ^ 2 = 1 / 2) (hj : (a j) ^ 2 = 1 / 2)
    (hrest : ∀ k, k ≠ i → k ≠ j → a k = 0) : PairOrbit a := by
  classical
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ^ 2 = 1 / 2 := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsum := sum_with_two_exceptions a j i hij.symm 0 hrest
  rw [ha.1] at hsum
  have hz : a i + a j = 0 := by linarith
  have hfac : (a i - c) * (a i + c) = 0 := by nlinarith [hi, hc]
  rcases mul_eq_zero.mp hfac with hp | hn
  · have hai : a i = c := by linarith
    have haj : a j = -c := by linarith
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [signedPair, hij, hai, c]
    · by_cases hkj : k = j
      · subst k; simp [signedPair, hij.symm, haj, c]
      · simp [signedPair, hki, hkj, hrest k hki hkj]
  · have hai : a i = -c := by linarith
    have haj : a j = c := by linarith
    refine ⟨j, i, hij.symm, ?_⟩
    funext k
    by_cases hki : k = i
    · subst k; simp [signedPair, hij, hai, c]
    · by_cases hkj : k = j
      · subst k; simp [signedPair, hij.symm, haj, c]
      · simp [signedPair, hki, hkj, hrest k hki hkj]

theorem admissible_two_pairOrbit (a : Fin 2 → ℝ) (ha : Admissible a) : PairOrbit a := by
  have hz : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using ha.1
  have hn : (a 0) ^ 2 + (a 1) ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ha.2
  have hneg : a 1 = -a 0 := by linarith
  have h0 : (a 0) ^ 2 = 1 / 2 := by rw [hneg] at hn; nlinarith
  have h1 : (a 1) ^ 2 = 1 / 2 := by rw [hneg]; nlinarith
  apply pair_pattern_to_orbit a ha 0 1 (by decide) h0 h1
  intro k hk0 hk1
  have hcases : k.val = 0 ∨ k.val = 1 := by have hh := k.isLt; omega
  rcases hcases with h | h
  · exact False.elim (hk0 (Fin.ext h))
  · exact False.elim (hk1 (Fin.ext h))

/-- The oriented full-support maximum is rigid, not merely reducible to a parameter. -/
theorem maximal_oriented_regular {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (hak : a k < 0) (hpos : ∀ i, i ≠ k → 0 < a i) :
    6 ≤ n ∧ ∃ j : Fin n, j ≠ k ∧ a = singleParameterVector n j k 1 := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨j, tau, hjk, htau, hform⟩ := maximal_single_parameter_form hn2 a ha hmax k hak hpos
  have hI : sectionIntegral a = scalarSectionIntegral (n - 2) tau := by
    rw [hform]
    exact singleParameterVector_integral hn2 j k hjk tau htau
  by_cases hsmall : n < 6
  · have hpair := hmax (twoCoordinate n) (twoCoordinate_admissible n hn2)
    rw [twoCoordinate_integral_value n hn2, hI] at hpair
    have hh := scalar_small_strict (n - 2) (by omega) (by omega) tau htau
    exact False.elim (not_lt_of_ge hpair hh)
  · have hreg := hmax (oneLarge n) (oneLarge_admissible n hn2)
    rw [oneLarge_integral_scalar_one n hn2, hI] at hreg
    have hbound := sectionMaximumConjecture_proved n hn2 a ha
    rw [ite_eq_right hsmall, oneLarge_integral_scalar_one n hn2, hI] at hbound
    have heq : scalarSectionIntegral (n - 2) tau = scalarSectionIntegral (n - 2) 1 := le_antisymm hbound hreg
    have ht := (scalar_large_eq_iff (n - 2) (by omega) tau htau).1 heq
    rw [ht] at hform
    exact ⟨by omega, j, hjk, hform⟩

/-- Every global maximizer belongs to exactly the proposed permutation/sign orbit. -/
theorem maximal_extremalOrbit (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) : ExtremalOrbit a := by
  classical
  by_cases hn2 : n = 2
  · subst n
    exact admissible_two_pairOrbit a ha
  have hn3 : 3 ≤ n := by omega
  rcases maximal_structure_dichotomy a ha hmax with ⟨i, j, hij, hi, hj, hrest⟩ | ⟨k, hnz, hsign⟩
  · by_cases hsmall : n < 6
    · change (if n < 6 then PairOrbit a else RegularOrbit a)
      rw [ite_eq_left hsmall]
      exact pair_pattern_to_orbit a ha i j hij hi hj hrest
    · have hI : sectionIntegral a = pairEndpointValue :=
        (sectionIntegral_two_support hn a i j hij hi hj hrest).trans (twoCoordinate_integral_value n hn)
      have hh := hmax (oneLarge n) (oneLarge_admissible n hn)
      rw [oneLarge_integral_scalar_one n hn, hI] at hh
      exact False.elim (not_lt_of_ge hh (pair_lt_scalar_one (n - 2) (by omega)))
  · by_cases hak : a k < 0
    · have hpos : ∀ i, i ≠ k → 0 < a i := by
        intro i hik
        rcases mul_neg_iff.mp (hsign i hik) with h | h
        · exact h.1
        · exact False.elim (not_lt_of_gt hak h.2)
      obtain ⟨hn6, j, hjk, hform⟩ := maximal_oriented_regular hn3 a ha hmax k hak hpos
      change (if n < 6 then PairOrbit a else RegularOrbit a)
      rw [ite_eq_right (by omega : ¬n < 6)]
      exact ⟨j, k, hjk, Or.inl hform⟩
    · let b : Fin n → ℝ := fun i => -a i
      have hb : Admissible b := admissible_neg a ha
      have hIb : sectionIntegral b = sectionIntegral a := sectionIntegral_neg a
      have hbmax : ∀ c : Fin n → ℝ, Admissible c → sectionIntegral c ≤ sectionIntegral b := by
        intro c hc; rw [hIb]; exact hmax c hc
      have hakpos : 0 < a k := lt_of_le_of_ne (le_of_not_gt hak) (Ne.symm (hnz k))
      have hbk : b k < 0 := neg_neg_of_pos hakpos
      have hbpos : ∀ i, i ≠ k → 0 < b i := by
        intro i hik
        rcases mul_neg_iff.mp (hsign i hik) with h | h
        · exact False.elim (not_lt_of_gt hakpos h.2)
        · exact neg_pos.mpr h.1
      obtain ⟨hn6, j, hjk, hform⟩ := maximal_oriented_regular hn3 b hb hbmax k hbk hbpos
      change (if n < 6 then PairOrbit a else RegularOrbit a)
      rw [ite_eq_right (by omega : ¬n < 6)]
      refine ⟨j, k, hjk, Or.inr ?_⟩
      funext i
      have hh := congrFun hform i
      change -a i = singleParameterVector n j k 1 i at hh
      linarith

theorem pairOrbit_integral {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ho : PairOrbit a) :
    sectionIntegral a = sectionIntegral (twoCoordinate n) := by
  obtain ⟨i, j, hij, rfl⟩ := ho
  have hc : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  apply sectionIntegral_two_support hn _ i j hij
  · simp [signedPair, hij, hc]
  · simp [signedPair, hij.symm, hc]
  · intro k hki hkj; simp [signedPair, hki, hkj]

theorem regularOrbit_integral {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ho : RegularOrbit a) :
    sectionIntegral a = sectionIntegral (oneLarge n) := by
  obtain ⟨j, k, hjk, hform | hform⟩ := ho
  · rw [hform, singleParameterVector_integral hn j k hjk 1 (by norm_num), oneLarge_integral_scalar_one n hn]
  · rw [hform, sectionIntegral_neg, singleParameterVector_integral hn j k hjk 1 (by norm_num), oneLarge_integral_scalar_one n hn]

/-- Complete equality classification for the original inequality. -/
theorem integral_eq_max_iff_orbit (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : Admissible a) :
    sectionIntegral a = sectionIntegral (if n < 6 then twoCoordinate n else oneLarge n) ↔ ExtremalOrbit a := by
  constructor
  · intro heq
    apply maximal_extremalOrbit n hn a ha
    intro b hb
    rw [heq]
    exact sectionMaximumConjecture_proved n hn b hb
  · intro ho
    by_cases hsmall : n < 6
    · rw [ite_eq_left hsmall]
      apply pairOrbit_integral hn a
      simpa only [ExtremalOrbit, ite_eq_left hsmall] using ho
    · rw [ite_eq_right hsmall]
      apply regularOrbit_integral hn a
      simpa only [ExtremalOrbit, ite_eq_right hsmall] using ho

#print axioms maximal_extremalOrbit
#print axioms integral_eq_max_iff_orbit

end SectionProof


