module

public import SectionProof.StationaryProfile

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem sectionKernel_two_support {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (hi : (a i) ^ 2 = 1 / 2) (hj : (a j) ^ 2 = 1 / 2)
    (hs : ∀ k, k ≠ i → k ≠ j → a k = 0) (t : ℝ) :
    sectionKernel a t = (1 + (1 / 2 : ℝ) * t ^ 2)⁻¹ ^ 2 := by
  classical
  unfold sectionKernel
  rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij
    (fun k _ hk => by rw [hs k hk.1 hk.2]; norm_num)]
  rw [hi, hj]
  ring

theorem sectionIntegral_two_support {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hi : (a i) ^ 2 = 1 / 2) (hj : (a j) ^ 2 = 1 / 2)
    (hs : ∀ k, k ≠ i → k ≠ j → a k = 0) :
    sectionIntegral a = sectionIntegral (twoCoordinate n) := by
  let r : Fin n := ⟨0, by omega⟩
  let s : Fin n := ⟨1, by omega⟩
  have hrs : r ≠ s := by intro h; have hh := congrArg Fin.val h; simp [r, s] at hh
  have hc : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr : (twoCoordinate n r) ^ 2 = 1 / 2 := by simp [twoCoordinate, r, hc]
  have hss : (twoCoordinate n s) ^ 2 = 1 / 2 := by simp [twoCoordinate, s, hc]
  have hz : ∀ k, k ≠ r → k ≠ s → twoCoordinate n k = 0 := by
    intro k hkr hks
    have h0 : k.val ≠ 0 := by intro h; exact hkr (Fin.ext h)
    have h1 : k.val ≠ 1 := by intro h; exact hks (Fin.ext h)
    simp [twoCoordinate, h0, h1]
  change (∫ t in Ioi (0 : ℝ), sectionKernel a t) =
    ∫ t in Ioi (0 : ℝ), sectionKernel (twoCoordinate n) t
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  rw [sectionKernel_two_support a i j hij hi hj hs,
    sectionKernel_two_support (twoCoordinate n) r s hrs hr hss hz]

/-- Orienting the unique exceptional coordinate needs no extra maximization assumption. -/
theorem orient_unique_maximizer {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (k : Fin n) (htop : ∀ i, i ≠ k → (a i) ^ 2 < (a k) ^ 2) :
    ∃ b : Fin n → ℝ, Admissible b ∧ sectionIntegral b = sectionIntegral a ∧
      (∀ c : Fin n → ℝ, Admissible c → sectionIntegral c ≤ sectionIntegral b) ∧
      b k < 0 ∧ (∀ i, b i ≠ 0) ∧ (∀ i, i ≠ k → 0 < b i) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ i, stationaryProfile b (b i) = C) := by
  have hnz := (maximal_unique_top_opposite_signs a ha hmax k htop).1
  by_cases hk : a k < 0
  · have hp := maximal_positive_profile_level a ha hmax k htop hk
    exact ⟨a, ha, rfl, hmax, hk, hnz, hp.1, hp.2⟩
  · let b : Fin n → ℝ := fun i => -a i
    have hb : Admissible b := admissible_neg a ha
    have hI : sectionIntegral b = sectionIntegral a := sectionIntegral_neg a
    have hbmax : ∀ c : Fin n → ℝ, Admissible c → sectionIntegral c ≤ sectionIntegral b := by
      intro c hc
      rw [hI]
      exact hmax c hc
    have hbtop : ∀ i, i ≠ k → (b i) ^ 2 < (b k) ^ 2 := by
      intro i hik
      simpa only [b, neg_sq] using htop i hik
    have hbk : b k < 0 := neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm (hnz k)))
    have hp := maximal_positive_profile_level b hb hbmax k hbtop hbk
    exact ⟨b, hb, hI, hbmax, hbk,
      (maximal_unique_top_opposite_signs b hb hbmax k hbtop).1, hp.1, hp.2⟩

/-- An unconditional end-to-end first reduction, including existence, orientation,
and the actual integral profile equations for the full-support branch. -/
theorem exists_reduced_maximizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : Fin n → ℝ, Admissible a ∧
      (∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) ∧
      (sectionIntegral a = sectionIntegral (twoCoordinate n) ∨
        ∃ k, a k < 0 ∧ (∀ i, a i ≠ 0) ∧ (∀ i, i ≠ k → 0 < a i) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ i, stationaryProfile a (a i) = C) := by
  classical
  obtain ⟨a, ha, hmax⟩ := exists_sectionIntegral_maximizer n hn
  obtain ⟨r, hr⟩ := admissible_has_nonzero a ha
  obtain ⟨k, _, htop⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => (a i) ^ 2) ⟨r, Finset.mem_univ r⟩
  have ht : ∀ i, (a i) ^ 2 ≤ (a k) ^ 2 := fun i => htop i (Finset.mem_univ i)
  by_cases hrep : ∃ j, j ≠ k ∧ (a j) ^ 2 = (a k) ^ 2
  · obtain ⟨j, hjk, heq⟩ := hrep
    obtain ⟨hk, hj, hs⟩ := maximal_repeated_top_two_support a ha hmax k j hjk.symm heq.symm ht
    exact ⟨a, ha, hmax, Or.inl (sectionIntegral_two_support hn a k j hjk.symm hk hj hs)⟩
  · have hu : ∀ i, i ≠ k → (a i) ^ 2 < (a k) ^ 2 := by
      intro i hik
      exact lt_of_le_of_ne (ht i) (by intro heq; exact hrep ⟨i, hik, heq⟩)
    obtain ⟨b, hb, hI, hbmax, hbk, hbnz, hbpos, hC⟩ := orient_unique_maximizer a ha hmax k hu
    exact ⟨b, hb, hbmax, Or.inr ⟨k, hbk, hbnz, hbpos, hC⟩⟩

#print axioms sectionIntegral_two_support
#print axioms exists_reduced_maximizer

end SectionProof

