module

public import SectionProof.FiberBoundary
public import SectionProof.FiberEqualBoundary
public import SectionProof.FiberProfiles

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem sum_squares_lt_square_sum_two_positive {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hpos : ∀ u ∈ s, 0 ≤ f u)
    (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hfi : 0 < f i) (hfj : 0 < f j) :
    (∑ u ∈ s, (f u) ^ 2) < (∑ u ∈ s, f u) ^ 2 := by
  have hpair : f i + f j ≤ ∑ u ∈ s, f u := by
    have hsub : ({i,j} : Finset ι) ⊆ s := by
      intro u hu
      have h : u = i ∨ u = j := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
      rcases h with h | h <;> subst u <;> assumption
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hpos u hu)
    simpa [Finset.sum_pair hij] using hh
  have hsum : f i < ∑ u ∈ s, f u := by linarith only [hpair,hfj]
  have hterm : (f i) ^ 2 < f i * (∑ u ∈ s, f u) := by
    simpa only [pow_two] using mul_lt_mul_of_pos_left hsum hfi
  have hstrict : (∑ u ∈ s, (f u) ^ 2) < ∑ u ∈ s, f u * (∑ v ∈ s, f v) := by
    apply Finset.sum_lt_sum
    · intro u hu
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (Finset.single_le_sum hpos hu) (hpos u hu)
    · exact ⟨i,hi,hterm⟩
  rw [← Finset.sum_mul] at hstrict
  simpa only [pow_two] using hstrict

theorem single_sign_coordinate_sq_gt_half {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) (k : Fin n)
    (hpos : ∀ i, i ≠ k → 0 < a i) : (1 / 2 : ℝ) < (a k) ^ 2 := by
  classical
  let s := Finset.univ.erase k
  have hcard : 1 < s.card := by dsimp [s]; simp; omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
  have hnonneg : ∀ u ∈ s, 0 ≤ a u := fun u hu => (hpos u (Finset.ne_of_mem_erase hu)).le
  have hg := sum_squares_lt_square_sum_two_positive s a hnonneg i j hi hj hij
    (hpos i (Finset.ne_of_mem_erase hi)) (hpos j (Finset.ne_of_mem_erase hj))
  have hsum : (∑ u ∈ s, a u) + a k = 0 := by
    rw [Finset.sum_erase_add Finset.univ a (Finset.mem_univ k)]
    exact ha.1
  have hsq : (∑ u ∈ s, (a u) ^ 2) + (a k) ^ 2 = 1 := by
    rw [Finset.sum_erase_add Finset.univ (fun u => (a u) ^ 2) (Finset.mem_univ k)]
    exact ha.2
  have hsv : (∑ u ∈ s, a u) = -a k := by linarith only [hsum]
  rw [hsv,neg_sq] at hg
  linarith only [hg,hsq]

theorem fiber_has_two_positive {n : ℕ} (k : Fin n) (c : ℝ) (hc : c < 0)
    (hc2 : (1 / 2 : ℝ) < c ^ 2) (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c) :
    ∃ i j : Fin n, i ≠ j ∧ 0 < a i ∧ 0 < a j := by
  classical
  let s := Finset.univ.erase k
  have hnonneg : ∀ u ∈ s, 0 ≤ a u := fun u hu => ha.2.2 u (Finset.ne_of_mem_erase hu)
  have hsum : (∑ u ∈ s, a u) + c = 0 := by
    rw [← ha.2.1,Finset.sum_erase_add Finset.univ a (Finset.mem_univ k)]
    exact ha.1.1
  have hsq : (∑ u ∈ s, (a u) ^ 2) + c ^ 2 = 1 := by
    rw [← ha.2.1,Finset.sum_erase_add Finset.univ (fun u => (a u) ^ 2) (Finset.mem_univ k)]
    exact ha.1.2
  have hsome : ∃ i ∈ s, 0 < a i := by
    by_contra h
    have hz : ∀ i ∈ s, a i = 0 := by
      intro i hi
      have hn : ¬0 < a i := by intro hp; exact h ⟨i,hi,hp⟩
      exact le_antisymm (le_of_not_gt hn) (hnonneg i hi)
    have hzero : (∑ u ∈ s, a u) = 0 := Finset.sum_eq_zero hz
    linarith only [hsum,hzero,hc]
  obtain ⟨i,hi,hpi⟩ := hsome
  by_cases hmore : ∃ j ∈ s, j ≠ i ∧ 0 < a j
  · obtain ⟨j,hj,hji,hpj⟩ := hmore
    exact ⟨i,j,hji.symm,hpi,hpj⟩
  · have hz : ∀ j ∈ s, j ≠ i → a j = 0 := by
      intro j hj hji
      have hn : ¬0 < a j := by intro hp; exact hmore ⟨j,hj,hji,hp⟩
      exact le_antisymm (le_of_not_gt hn) (hnonneg j hj)
    have hsi : (∑ u ∈ s, a u) = a i := Finset.sum_eq_single i hz (by simp [hi])
    have hqi : (∑ u ∈ s, (a u) ^ 2) = (a i) ^ 2 := by
      apply Finset.sum_eq_single i
      · intro j hj hji; rw [hz j hj hji]; norm_num
      · simp [hi]
    rw [hsi] at hsum
    rw [hqi] at hsq
    exfalso
    have hai : a i = -c := by linarith only [hsum]
    rw [hai,neg_sq] at hsq
    linarith only [hsq,hc2]

/-- Every closed-fiber maximum is interior in the positive coordinates when
the exceptional coordinate is above the two-coordinate threshold. -/
theorem fiber_maximizer_strictly_positive {n : ℕ} (k : Fin n) (c : ℝ) (hc : c < 0)
    (hc2 : (1 / 2 : ℝ) < c ^ 2) (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a) :
    ∀ l, l ≠ k → 0 < a l := by
  obtain ⟨i,j,hij,hi,hj⟩ := fiber_has_two_positive k c hc hc2 a ha
  intro l hlk
  have hn := ha.2.2 l hlk
  by_contra h
  have hl : a l = 0 := le_antisymm (le_of_not_gt h) hn
  by_cases heq : a i = a j
  · exact fiber_maximizer_no_zero_with_equal_positive k c hc a ha hmax i j l hij hi heq.symm hl
  · rcases lt_or_gt_of_ne heq with hijv | hjiv
    · exact fiber_maximizer_no_zero_with_distinct_positive k c hc a ha hmax j i l hi hijv hl
    · exact fiber_maximizer_no_zero_with_distinct_positive k c hc a ha hmax i j l hj hjiv hl

/-- The previously unformalized existence-and-boundary part of the fiber
envelope: an actual full-support fiber maximum exists and dominates the input. -/
theorem exists_positive_fixedSignFiber_maximizer {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) (k : Fin n) (hk : a k < 0)
    (hpos : ∀ i, i ≠ k → 0 < a i) :
    ∃ b : Fin n → ℝ, Admissible b ∧ b k = a k ∧ (∀ i, i ≠ k → 0 < b i) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      ∀ x ∈ fixedSignFiber k (a k), sectionIntegral x ≤ sectionIntegral b := by
  obtain ⟨b,hb,hI,hmax⟩ := exists_fixedSignFiber_maximizer a ha k (fun i hi => (hpos i hi).le)
  have hposb := fiber_maximizer_strictly_positive k (a k) hk
    (single_sign_coordinate_sq_gt_half hn a ha k hpos) b hb hmax
  exact ⟨b,hb.1,hb.2.1,hposb,hI,hmax⟩

#print axioms fiber_maximizer_strictly_positive
#print axioms exists_positive_fixedSignFiber_maximizer

end SectionProof
