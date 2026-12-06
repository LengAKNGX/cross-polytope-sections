module

public import SectionProof.FiberInsertion

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem equal_insertion_estimates (r e : ℝ) (hr : 0 < r) (he : 0 < e) (her : e ≤ r / 4) :
    0 ≤ insertionDiscriminant r r e ∧ 0 ≤ insertionHigh r r e ∧ 0 ≤ insertionLow r r e ∧
      r ^ 3 * e ≤ ((insertionHigh r r e) ^ 2 - r ^ 2) ^ 2 +
        ((insertionLow r r e) ^ 2 - r ^ 2) ^ 2 := by
  let D := insertionDiscriminant r r e
  have hD : D = 4 * r * e - 3 * e ^ 2 := by dsimp [D,insertionDiscriminant]; ring
  have hDlow : 2 * r * e ≤ D := by
    have hh := mul_nonneg he.le (show 0 ≤ 2 * r - 3 * e by linarith)
    nlinarith only [hD,hh]
  have hD0 : 0 ≤ D := le_trans (by positivity) hDlow
  have hDup : D ≤ r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left her hr.le
    nlinarith only [hD,hh,sq_nonneg e]
  have hs0 := Real.sqrt_nonneg D
  have hs2 := Real.sq_sqrt hD0
  have hsu : Real.sqrt D ≤ r := by nlinarith only [hs0,hs2,hDup,hr]
  have hh : 0 ≤ insertionHigh r r e := by
    change 0 ≤ (r + r - e + Real.sqrt D) / 2
    linarith
  have hl : 0 ≤ insertionLow r r e := by
    change 0 ≤ (r + r - e - Real.sqrt D) / 2
    linarith
  refine ⟨hD0,hh,hl,?_⟩
  have hdiff : ((insertionHigh r r e) ^ 2 - r ^ 2) -
      ((insertionLow r r e) ^ 2 - r ^ 2) = (2 * r - e) * Real.sqrt D := by
    unfold insertionHigh insertionLow
    dsimp [D]
    ring
  have hdif2 := congrArg (fun x : ℝ => x ^ 2) hdiff
  rw [mul_pow,hs2] at hdif2
  have hleft : r ^ 2 ≤ (2 * r - e) ^ 2 := by nlinarith
  have hprod := mul_le_mul hleft hDlow (by positivity : 0 ≤ 2 * r * e)
    (sq_nonneg (2 * r - e))
  nlinarith only [hdif2,hprod,sq_nonneg (((insertionHigh r r e) ^ 2 - r ^ 2) +
    ((insertionLow r r e) ^ 2 - r ^ 2))]

theorem two_coordinate_square_errors_le {n : ℕ} (a b : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    ((b i) ^ 2 - (a i) ^ 2) ^ 2 + ((b j) ^ 2 - (a j) ^ 2) ^ 2 ≤
      squaredCoefficientDistance a b := by
  classical
  have h : (∑ u ∈ ({i,j} : Finset (Fin n)), ((b u) ^ 2 - (a u) ^ 2) ^ 2) ≤
      ∑ u : Fin n, ((b u) ^ 2 - (a u) ^ 2) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [Finset.sum_pair hij,squaredCoefficientDistance] using h

/-- Even equal positive active coordinates allow a strict improvement if
there is a zero coordinate. This is the degenerate boundary case. -/
theorem fiber_maximizer_no_zero_with_equal_positive {n : ℕ}
    (k : Fin n) (c : ℝ) (hc : c < 0) (a : Fin n → ℝ)
    (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (i j l : Fin n) (hij : i ≠ j) (hi : 0 < a i) (heq : a j = a i) (hl : a l = 0) : False := by
  have hj : 0 < a j := by rw [heq]; exact hi
  have hil : i ≠ l := by intro h; subst i; linarith
  have hjl : j ≠ l := by intro h; subst j; linarith
  have hki : k ≠ i := by intro h; subst i; linarith [ha.2.1]
  have hkj : k ≠ j := by intro h; subst j; linarith [ha.2.1]
  have hkl : k ≠ l := by intro h; subst l; linarith [ha.2.1]
  let r := a i
  let C := sectionGradient a i - sectionGradient a l
  have hr : 0 < r := hi
  have hC : 0 < C := by
    apply sub_pos.mpr
    apply sectionGradient_strict_mono a ha.1 l i
    rw [hl]
    simpa using sq_pos_of_pos hi
  let e := min (r / 4) (Real.exp (-1) * r ^ 3 / (240 * C))
  have he : 0 < e := by dsimp [e]; exact lt_min (by positivity) (by positivity)
  have her : e ≤ r / 4 := min_le_left _ _
  have heC : e ≤ Real.exp (-1) * r ^ 3 / (240 * C) := min_le_right _ _
  have heCb : C * e ≤ Real.exp (-1) * r ^ 3 / 240 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 240 * C)).1 heC
    nlinarith only [hh]
  obtain ⟨hD,hhigh,hlow,herr⟩ := equal_insertion_estimates r e hr he her
  let b := replaceThree a i j l (insertionHigh r r e) (insertionLow r r e) e
  have hb : b ∈ fixedSignFiber k c := by
    apply replaceThree_mem_fiber k c a ha i j l hij hil hjl hki hkj hkl
      _ _ _ hhigh hlow he.le
    · simpa [r,heq,hl] using insertion_sum r r e
    · simpa [r,heq,hl] using insertion_squares r r e hD
  have hg : sectionGradient a j = sectionGradient a i :=
    sectionGradient_eq_of_sq_eq a j i (by rw [heq])
  have hQ : diagonalForm (sectionGradient a) b = diagonalForm (sectionGradient a) a - C * e ^ 2 := by
    dsimp [b]
    rw [replaceThree_diagonal _ _ _ _ _ hij hil hjl,hg,heq,hl]
    have hs := insertion_squares r r e hD
    have hm := congrArg (fun x : ℝ => sectionGradient a i * x) hs
    dsimp only [C,r]
    nlinarith only [hm]
  have hDist : r ^ 3 * e ≤ squaredCoefficientDistance a b := by
    have hh := two_coordinate_square_errors_le a b i j hij
    have hbi : b i = insertionHigh r r e := by simp [b,replaceThree]
    have hbj : b j = insertionLow r r e := by simp [b,replaceThree,hij.symm]
    rw [hbi,hbj,heq] at hh
    exact herr.trans hh
  have hs := fiber_maximizer_support_control k c a ha hmax b hb
  rw [hQ] at hs
  have hlow := mul_le_mul_of_nonneg_left hDist
    (show 0 ≤ Real.exp (-1) / 120 by positivity)
  have hup := mul_le_mul_of_nonneg_right heCb he.le
  have hp : 0 < Real.exp (-1) * r ^ 3 * e := by positivity
  nlinarith only [hs,hlow,hup,hp]

#print axioms equal_insertion_estimates
#print axioms fiber_maximizer_no_zero_with_equal_positive

end SectionProof
