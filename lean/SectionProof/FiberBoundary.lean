module

public import SectionProof.FiberInsertion

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem right_local_max_derivative_nonpos (f : ℝ → ℝ) (d : ℝ)
    (hmax : IsLocalMaxOn f (Ici 0) 0) (hd : HasDerivAt f d 0) : d ≤ 0 := by
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply one_mem_posTangentConeAt_iff_frequently.mpr
    have he : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ici (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact he.le
    exact he.frequently
  have hh := hmax.hasFDerivWithinAt_nonpos
    (hasDerivAt_iff_hasFDerivAt.1 hd).hasFDerivWithinAt hcone
  simpa using hh

/-- A zero coordinate and two distinct positive coordinates cannot coexist at
a fiber maximizer. The proof only differentiates a quadratic polynomial
along an explicit feasible curve, never the original improper integral. -/
theorem fiber_maximizer_no_zero_with_distinct_positive {n : ℕ}
    (k : Fin n) (c : ℝ) (hc : c < 0) (a : Fin n → ℝ)
    (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (i j l : Fin n) (hj : 0 < a j) (hji : a j < a i) (hl : a l = 0) : False := by
  have hi : 0 < a i := hj.trans hji
  have hij : i ≠ j := by intro h; subst i; exact lt_irrefl _ hji
  have hil : i ≠ l := by intro h; subst i; linarith
  have hjl : j ≠ l := by intro h; subst j; linarith
  have hki : k ≠ i := by intro h; subst i; linarith [ha.2.1]
  have hkj : k ≠ j := by intro h; subst j; linarith [ha.2.1]
  have hkl : k ≠ l := by intro h; subst l; linarith [ha.2.1]
  let r := a i
  let s := a j
  let G := fun e : ℝ => sectionGradient a i * ((insertionHigh r s e) ^ 2 - r ^ 2) +
    sectionGradient a j * ((insertionLow r s e) ^ 2 - s ^ 2) + sectionGradient a l * e ^ 2
  have hrs : s < r := hji
  obtain ⟨hhigh,hlow⟩ := hasDerivAt_insertion r s hrs
  obtain ⟨hhigh0,hlow0⟩ := insertion_at_zero r s hrs
  have hG0 : G 0 = 0 := by simp [G,hhigh0,hlow0]
  have hD0 : 0 < insertionDiscriminant r s 0 := by
    simpa [insertionDiscriminant] using sq_pos_of_ne_zero (sub_pos.mpr hrs).ne'
  have hDc : Continuous (insertionDiscriminant r s) := by
    unfold insertionDiscriminant
    fun_prop
  have hDe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < insertionDiscriminant r s e :=
    hDc.continuousAt.eventually (Ioi_mem_nhds hD0)
  have hhe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < insertionHigh r s e :=
    hhigh.continuousAt.eventually (Ioi_mem_nhds (by rw [hhigh0]; exact hi))
  have hle : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < insertionLow r s e :=
    hlow.continuousAt.eventually (Ioi_mem_nhds (by rw [hlow0]; exact hj))
  have hmem : ∀ᶠ e in 𝓝 (0 : ℝ), 0 ≤ e →
      replaceThree a i j l (insertionHigh r s e) (insertionLow r s e) e ∈ fixedSignFiber k c := by
    filter_upwards [hDe,hhe,hle] with e hD hh hL he
    apply replaceThree_mem_fiber k c a ha i j l hij hil hjl hki hkj hkl
      _ _ _ hh.le hL.le he
    · simpa [r,s,hl] using insertion_sum r s e
    · simpa [r,s,hl] using insertion_squares r s e hD.le
  have hGM : IsLocalMaxOn G (Ici 0) 0 := by
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e he he0
    have hb := he he0
    have hQ := fiber_maximizer_quadratic_max k c a ha hmax _ hb
    have hE : diagonalForm (sectionGradient a)
        (replaceThree a i j l (insertionHigh r s e) (insertionLow r s e) e) =
        diagonalForm (sectionGradient a) a + G e := by
      rw [replaceThree_diagonal _ _ _ _ _ hij hil hjl]
      dsimp [G,r,s]
      rw [hl]
      ring
    rw [hE] at hQ
    rw [hG0]
    linarith only [hQ]
  have hgd : HasDerivAt G
      (2 * r * s * (sectionGradient a i - sectionGradient a j) / (r - s)) 0 :=
    hasDerivAt_insertion_gain r s _ _ _ hrs
  have hnonpos := right_local_max_derivative_nonpos G _ hGM hgd
  have hw : sectionGradient a j < sectionGradient a i := by
    apply sectionGradient_strict_mono a ha.1 j i
    have hp := mul_pos (sub_pos.mpr hji) (add_pos hi hj)
    nlinarith only [hp]
  have hpositive : 0 < 2 * r * s * (sectionGradient a i - sectionGradient a j) / (r - s) := by
    have hr : 0 < r := hi
    have hs : 0 < s := hj
    have hg : 0 < sectionGradient a i - sectionGradient a j := sub_pos.mpr hw
    have hrs0 : 0 < r - s := sub_pos.mpr hrs
    positivity
  exact (not_le_of_gt hpositive) hnonpos

/-- All active positive coordinates of a boundary fiber maximizer are equal.
The remaining equal-active boundary case requires a different perturbation. -/
theorem fiber_boundary_active_values_equal {n : ℕ}
    (k : Fin n) (c : ℝ) (hc : c < 0) (a : Fin n → ℝ)
    (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (l : Fin n) (hl : a l = 0) (i j : Fin n) (hi : 0 < a i) (hj : 0 < a j) :
    a i = a j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact fiber_maximizer_no_zero_with_distinct_positive k c hc a ha hmax j i l hi h hl
  · exact fiber_maximizer_no_zero_with_distinct_positive k c hc a ha hmax i j l hj h hl

#print axioms fiber_maximizer_no_zero_with_distinct_positive
#print axioms fiber_boundary_active_values_equal

end SectionProof
