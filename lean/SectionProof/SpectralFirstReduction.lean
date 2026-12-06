module

public import SectionProof.QuantitativeSupport

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem admissible_comp_equiv {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (e : Equiv.Perm (Fin n)) : Admissible (fun i => a (e i)) := by
  constructor
  · simpa only [Equiv.sum_comp] using ha.1
  · change (∑ i, (fun j => (a j) ^ 2) (e i)) = 1
    exact (Equiv.sum_comp e (fun j => (a j) ^ 2)).trans ha.2

theorem sectionIntegral_comp_equiv {n : ℕ} (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    sectionIntegral (fun i => a (e i)) = sectionIntegral a := by
  unfold sectionIntegral
  congr 1
  ext t
  exact Equiv.prod_comp e (fun i => (1 + (a i) ^ 2 * t ^ 2)⁻¹)

/-- Quantitative gradient ordering follows from the actual supporting remainder,
by swapping two coordinates. -/
theorem sectionGradient_quantitative_gap {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (k j : Fin n) (hgap : (a j) ^ 2 < (a k) ^ 2) :
    Real.exp (-1) / 60 * ((a k) ^ 2 - (a j) ^ 2) ≤
      sectionGradient a k - sectionGradient a j := by
  classical
  have hkj : k ≠ j := by intro h; subst j; exact lt_irrefl _ hgap
  let b : Fin n → ℝ := fun i => a (Equiv.swap k j i)
  have hb : Admissible b := admissible_comp_equiv a ha (Equiv.swap k j)
  have hI : sectionIntegral b = sectionIntegral a := sectionIntegral_comp_equiv a (Equiv.swap k j)
  have hbK : b k = a j := by simp [b]
  have hbJ : b j = a k := by simp [b]
  have hbR : ∀ i, i ≠ j → i ≠ k → b i = a i := by
    intro i hij hik
    simp [b, Equiv.swap_apply_of_ne_of_ne hik hij]
  have hQ : diagonalForm (sectionGradient a) b - diagonalForm (sectionGradient a) a =
      -(sectionGradient a k - sectionGradient a j) * ((a k) ^ 2 - (a j) ^ 2) := by
    unfold diagonalForm
    rw [← Finset.sum_sub_distrib]
    rw [sum_with_two_exceptions _ k j hkj 0 (by
      intro i hij hik
      rw [hbR i hij hik]
      ring)]
    rw [hbK, hbJ]
    ring
  have hD : squaredCoefficientDistance a b = 2 * ((a k) ^ 2 - (a j) ^ 2) ^ 2 := by
    unfold squaredCoefficientDistance
    rw [sum_with_two_exceptions _ k j hkj 0 (by
      intro i hij hik
      rw [hbR i hij hik]
      ring)]
    rw [hbK, hbJ]
    ring
  have hs := sectionIntegral_support_quadratic a b ha hb
  have hlin : sectionIntegral a +
      (diagonalForm (sectionGradient a) b - diagonalForm (sectionGradient a) a) +
      Real.exp (-1) / 120 * squaredCoefficientDistance a b ≤ sectionIntegral b := by
    linarith
  rw [hQ, hD, hI] at hlin
  have hd : 0 < (a k) ^ 2 - (a j) ^ 2 := sub_pos.mpr hgap
  nlinarith

noncomputable def coefficientInner {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

theorem squaredNorm_sub_scaled {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b) (c : ℝ) :
    squaredNorm (fun i => a i - c * b i) = 1 - 2 * c * coefficientInner a b + c ^ 2 := by
  have hid (i : Fin n) : (a i - c * b i) ^ 2 =
      (a i) ^ 2 - 2 * c * (a i * b i) + c ^ 2 * (b i) ^ 2 := by ring
  unfold squaredNorm
  simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [ha.2, hb.2]
  unfold coefficientInner
  ring

theorem stationary_weighted_cross {n : ℕ} (w b a : Fin n → ℝ) (hb : Admissible b)
    (hm : ∀ x : Fin n → ℝ, Admissible x → diagonalForm w x ≤ diagonalForm w b)
    (ha0 : (∑ i, a i) = 0) :
    (∑ i, w i * a i * b i) = diagonalForm w b * coefficientInner a b := by
  obtain ⟨k, hk⟩ := admissible_has_nonzero b hb
  have hs := quadratic_stationarity w b hb hm
  have hconst : ∀ i, (w i - diagonalForm w b) * b i =
      (w k - diagonalForm w b) * b k := fun i => hs i k
  have hzero : (∑ i, (w i - diagonalForm w b) * b i * a i) = 0 := by
    simp_rw [hconst, ← Finset.mul_sum, ha0, mul_zero]
  have hid (i : Fin n) : (w i - diagonalForm w b) * b i * a i =
      w i * a i * b i - diagonalForm w b * (a i * b i) := by ring
  simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum] at hzero
  exact sub_eq_zero.mp hzero

theorem rayleigh_deficit_controls_line {n : ℕ} (w a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b)
    (hm : ∀ x : Fin n → ℝ, Admissible x → diagonalForm w x ≤ diagonalForm w b)
    (k : Fin n) (hbk : b k ≠ 0) (r : ℝ)
    (hsep : ∀ i, i ≠ k → r ≤ diagonalForm w b - w i) :
    r * (1 - (coefficientInner a b) ^ 2) ≤ diagonalForm w b - diagonalForm w a := by
  let c : ℝ := a k / b k
  let y : Fin n → ℝ := fun i => a i - c * b i
  have hyk : y k = 0 := by dsimp [y, c]; field_simp; ring
  have hnorm : squaredNorm y = 1 - 2 * c * coefficientInner a b + c ^ 2 :=
    squaredNorm_sub_scaled a b ha hb c
  have hcross := stationary_weighted_cross w b a hb hm ha.1
  have hQ : diagonalForm w y = diagonalForm w a -
      2 * c * (diagonalForm w b * coefficientInner a b) + c ^ 2 * diagonalForm w b := by
    have hid (i : Fin n) : w i * (a i - c * b i) ^ 2 =
        w i * (a i) ^ 2 - 2 * c * (w i * a i * b i) + c ^ 2 * (w i * (b i) ^ 2) := by ring
    unfold diagonalForm
    dsimp [y]
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcross]
    rfl
  have hE : (∑ i, (diagonalForm w b - w i) * (y i) ^ 2) =
      diagonalForm w b - diagonalForm w a := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change diagonalForm w b * squaredNorm y - diagonalForm w y = _
    rw [hnorm, hQ]
    ring
  have hsum : r * squaredNorm y ≤ ∑ i, (diagonalForm w b - w i) * (y i) ^ 2 := by
    unfold squaredNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hik : i = k
    · simp [hik, hyk]
    · exact mul_le_mul_of_nonneg_right (hsep i hik) (sq_nonneg (y i))
  rw [hE] at hsum
  by_cases hr : 0 ≤ r
  · have hh := mul_nonneg hr (sq_nonneg (c - coefficientInner a b))
    rw [hnorm] at hsum
    nlinarith
  · have hQa := hm a ha
    have hn : 0 ≤ squaredNorm (fun i => a i - coefficientInner a b * b i) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [squaredNorm_sub_scaled a b ha hb] at hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (by nlinarith :
      0 ≤ 1 - (coefficientInner a b) ^ 2)
    exact hh.trans (sub_nonneg.mpr hQa)

theorem rayleigh_deficit_controls_vector {n : ℕ} (w a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b)
    (hm : ∀ x : Fin n → ℝ, Admissible x → diagonalForm w x ≤ diagonalForm w b)
    (k : Fin n) (hbk : b k ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (hsep : ∀ i, i ≠ k → r ≤ diagonalForm w b - w i) :
    r / 2 * min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
      diagonalForm w b - diagonalForm w a := by
  have hline := rayleigh_deficit_controls_line w a b ha hb hm k hbk r hsep
  have hDpos : squaredDistance a b = 2 - 2 * coefficientInner a b := by
    have hh := squaredNorm_sub_scaled a b ha hb 1
    have heq : squaredNorm (fun i => a i - 1 * b i) = squaredDistance a b := by
      simp [squaredNorm, squaredDistance]
    rw [heq] at hh
    linarith
  have hDneg : squaredDistance a (fun i => -b i) = 2 + 2 * coefficientInner a b := by
    have hh := squaredNorm_sub_scaled a b ha hb (-1)
    have heq : squaredNorm (fun i => a i - (-1) * b i) = squaredDistance a (fun i => -b i) := by
      simp [squaredNorm, squaredDistance]
    rw [heq] at hh
    linarith
  have hn : 0 ≤ squaredNorm (fun i => a i - coefficientInner a b * b i) :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [squaredNorm_sub_scaled a b ha hb] at hn
  have hs : (coefficientInner a b) ^ 2 ≤ 1 := by nlinarith
  by_cases hp : 0 ≤ coefficientInner a b
  · have hsU : coefficientInner a b ≤ 1 := by nlinarith
    have hcomp : min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
        2 * (1 - (coefficientInner a b) ^ 2) := by
      have hh : min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
          2 - 2 * coefficientInner a b := (min_le_left _ _).trans_eq hDpos
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hsU)]
    have hh := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ r / 2 by positivity)
    nlinarith
  · have hsL : -1 ≤ coefficientInner a b := by nlinarith
    have hcomp : min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
        2 * (1 - (coefficientInner a b) ^ 2) := by
      have hh : min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
          2 + 2 * coefficientInner a b := (min_le_right _ _).trans_eq hDneg
      nlinarith [mul_nonneg (show 0 ≤ -coefficientInner a b by linarith)
        (show 0 ≤ 1 + coefficientInner a b by linarith)]
    have hh := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ r / 2 by positivity)
    nlinarith

theorem near_maximum_vector_first_reduction_gap (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) (k : Fin n) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ i, i ≠ k → (a i) ^ 2 + g ≤ (a k) ^ 2) :
    ∃ b : Fin n → ℝ, Admissible b ∧ (∀ i, b i ≠ 0) ∧
      (∀ i, i ≠ k → b i * b k < 0) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      Real.exp (-1) / 240 * g *
        min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
          maxSectionValue n - sectionIntegral a := by
  classical
  obtain ⟨u, v, huv, hu, hv⟩ := admissible_has_two_nonzero a ha
  have hex : ∃ l : Fin n, l ≠ k := by
    by_cases huk : u = k
    · exact ⟨v, by intro h; exact huv (huk.trans h.symm)⟩
    · exact ⟨u, huk⟩
  obtain ⟨l, hl⟩ := hex
  obtain ⟨j, hjmem, hjtop⟩ := Finset.exists_max_image (Finset.univ.erase k)
    (fun i : Fin n => (a i) ^ 2) ⟨l, by simp [hl]⟩
  have hjk : j ≠ k := Finset.ne_of_mem_erase hjmem
  let w := sectionGradient a
  have hwt : ∀ i, i ≠ k → w i < w k := by
    intro i hik
    exact (sectionGradient_lt_iff a ha i k).2 (by linarith [hgap i hik])
  have hsecond : ∀ i, i ≠ k → w i ≤ w j := by
    intro i hik
    exact (sectionGradient_le_iff a ha i j).2 (hjtop i (by simp [hik]))
  have hgrad : Real.exp (-1) / 60 * g ≤ w k - w j := by
    have hh := sectionGradient_quantitative_gap a ha k j (by linarith [hgap j hjk])
    have hc : 0 ≤ Real.exp (-1) / 60 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hgap j hjk) hc
    dsimp [w]
    nlinarith
  obtain ⟨b, hb, hm, hs⟩ := exists_structured_rayleigh_maximizer n hn w
  have hsign := unique_top_rayleigh_signs w b hb hm k hwt
  have hsep : ∀ i, i ≠ k → Real.exp (-1) / 120 * g ≤ diagonalForm w b - w i := by
    intro i hik
    have hp := pair_rayleigh_bound w b hb hm k j hjk.symm
    have hh := hsecond i hik
    linarith
  have hvector := rayleigh_deficit_controls_vector w a b ha hb hm k (hsign.1 k)
    (Real.exp (-1) / 120 * g) (by positivity) hsep
  have hlow := (sectionIntegral_strictSquareSupport a ha).lower b hb
  have hmax : sectionIntegral b ≤ maxSectionValue n := sectionMaximumConjecture_proved n hn b hb
  refine ⟨b, hb, hsign.1, hsign.2, ?_, ?_⟩
  · have hh := hm a ha
    dsimp [w] at hh
    linarith
  dsimp [w] at hvector
  nlinarith [hvector, hlow]

theorem near_maximum_vector_first_reduction_dominant (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) (k : Fin n) (hk : 1 / 2 < (a k) ^ 2) :
    ∃ b : Fin n → ℝ, Admissible b ∧ (∀ i, b i ≠ 0) ∧
      (∀ i, i ≠ k → b i * b k < 0) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      Real.exp (-1) / 240 * (2 * (a k) ^ 2 - 1) *
        min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
          maxSectionValue n - sectionIntegral a := by
  apply near_maximum_vector_first_reduction_gap n hn a ha k (2 * (a k) ^ 2 - 1)
    (by linarith)
  intro i hik
  have hp : (a i) ^ 2 + (a k) ^ 2 ≤ 1 := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, k} : Finset (Fin n)))
      (fun j _ _ => sq_nonneg (a j))
    simpa [Finset.sum_pair hik, ha.2] using hh
  linarith

#print axioms sectionGradient_quantitative_gap
#print axioms rayleigh_deficit_controls_vector
#print axioms near_maximum_vector_first_reduction_gap
#print axioms near_maximum_vector_first_reduction_dominant

end SectionProof
