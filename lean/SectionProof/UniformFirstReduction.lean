module

public import SectionProof.SpectralFirstReduction
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem quadratic_sum_le_product {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + (∑ i ∈ s, x i) + ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, (x i) ^ 2) / 2 ≤
      ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hxi : 0 ≤ x i := hx i (Finset.mem_insert_self i s)
    have hxs : ∀ j ∈ s, 0 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hquad := Finset.sum_sq_le_sq_sum_of_nonneg hxs
    have hmul := mul_le_mul_of_nonneg_left (ih hxs) (show 0 ≤ 1 + x i by linarith)
    have herr := mul_nonneg hxi (sub_nonneg.mpr hquad)
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith

theorem kernel_cap_eight_fifteenths {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hcap : ∀ i, (a i) ^ 2 ≤ 8 / 15) (t : ℝ) :
    sectionKernel a t ≤
      ((1 + (16 / 25 : ℝ) * t ^ 2) * (1 + (9 / 25 : ℝ) * t ^ 2))⁻¹ := by
  have hfour : (∑ i, (a i) ^ 4) ≤ (8 / 15 : ℝ) := by
    calc
      (∑ i, (a i) ^ 4) ≤ ∑ i, (8 / 15 : ℝ) * (a i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith [mul_le_mul_of_nonneg_right (hcap i) (sq_nonneg (a i))]
      _ = _ := by rw [← Finset.mul_sum, ha.2, mul_one]
  have hs : (∑ i, (a i) ^ 2 * t ^ 2) = t ^ 2 := by
    rw [← Finset.sum_mul, ha.2, one_mul]
  have hs2 : (∑ i, ((a i) ^ 2 * t ^ 2) ^ 2) = t ^ 4 * (∑ i, (a i) ^ 4) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hp := quadratic_sum_le_product Finset.univ (fun i => (a i) ^ 2 * t ^ 2)
    (fun i _ => mul_nonneg (sq_nonneg (a i)) (sq_nonneg t))
  rw [hs, hs2] at hp
  have hden : (1 + (16 / 25 : ℝ) * t ^ 2) * (1 + (9 / 25 : ℝ) * t ^ 2) ≤
      ∏ i, (1 + (a i) ^ 2 * t ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hfour (show 0 ≤ t ^ 4 by positivity)
    nlinarith [sq_nonneg (t ^ 2)]
  have hpos : 0 < (1 + (16 / 25 : ℝ) * t ^ 2) * (1 + (9 / 25 : ℝ) * t ^ 2) := by positivity
  have hinv := one_div_le_one_div_of_le hpos hden
  simpa [sectionKernel, Finset.prod_inv_distrib, one_div] using hinv

theorem positive_cauchy_half_integral (c : ℝ) (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), (1 + (c * t) ^ 2)⁻¹) = Real.pi / (2 * c) := by
  rw [integral_comp_mul_left_Ioi (fun t : ℝ => (1 + t ^ 2)⁻¹) 0 hc]
  simp only [mul_zero, smul_eq_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  ring

theorem integral_cap_eight_fifteenths {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hcap : ∀ i, (a i) ^ 2 ≤ 8 / 15) : sectionIntegral a ≤ 5 * Real.pi / 14 := by
  let f : ℝ → ℝ := fun t =>
    (16 / 7 : ℝ) * (1 + ((4 / 5 : ℝ) * t) ^ 2)⁻¹ -
      (9 / 7 : ℝ) * (1 + ((3 / 5 : ℝ) * t) ^ 2)⁻¹
  have hA : IntegrableOn (fun t : ℝ => (1 + ((4 / 5 : ℝ) * t) ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_mul_sq (by norm_num : (4 / 5 : ℝ) ≠ 0)).integrableOn
  have hB : IntegrableOn (fun t : ℝ => (1 + ((3 / 5 : ℝ) * t) ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_mul_sq (by norm_num : (3 / 5 : ℝ) ≠ 0)).integrableOn
  have hfi : IntegrableOn f (Ioi 0) := (hA.const_mul (16 / 7)).sub (hB.const_mul (9 / 7))
  have hfid (t : ℝ) : f t =
      ((1 + (16 / 25 : ℝ) * t ^ 2) * (1 + (9 / 25 : ℝ) * t ^ 2))⁻¹ := by
    dsimp [f]
    have h1 : 1 + ((4 / 5 : ℝ) * t) ^ 2 ≠ 0 := by positivity
    have h2 : 1 + ((3 / 5 : ℝ) * t) ^ 2 ≠ 0 := by positivity
    have h3 : 1 + (16 / 25 : ℝ) * t ^ 2 ≠ 0 := by positivity
    have h4 : 1 + (9 / 25 : ℝ) * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hbnd := integral_mono (integrable_sectionKernel a ha).integrableOn hfi
    (fun t => (kernel_cap_eight_fifteenths a ha hcap t).trans_eq (hfid t).symm)
  have hvalue : (∫ t in Ioi (0 : ℝ), f t) = 5 * Real.pi / 14 := by
    dsimp [f]
    rw [integral_sub (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul,
      positive_cauchy_half_integral (4 / 5) (by norm_num),
      positive_cauchy_half_integral (3 / 5) (by norm_num)]
    ring
  rw [hvalue] at hbnd
  exact hbnd

theorem six_dimensional_positive_margin :
    5 * Real.pi / 14 + Real.pi / 2000 < scalarSectionIntegral 4 1 := by
  have hs := scalarSectionIntegral_finite_sq 4 (by norm_num) (by norm_num) 1 (by norm_num)
  norm_num [scalarDenominator, finiteN, finiteDen, finiteP] at hs
  have hp : 0 < scalarSectionIntegral 4 1 :=
    pairEndpointValue_pos.trans (pair_lt_scalar_one 4 (by norm_num))
  nlinarith [sq_pos_of_pos Real.pi_pos]

theorem maxSectionValue_ge_six (n : ℕ) (hn : 6 ≤ n) :
    scalarSectionIntegral 4 1 ≤ maxSectionValue n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let b : Fin (6 + m) → ℝ := Fin.addCases (oneLarge 6) (fun _ => 0)
  have h6 := oneLarge_admissible 6 (by norm_num)
  have hb : Admissible b := by
    constructor
    · simpa [b, Fin.sum_univ_add] using h6.1
    · simpa [b, Fin.sum_univ_add] using h6.2
  have hI : sectionIntegral b = sectionIntegral (oneLarge 6) := by
    unfold sectionIntegral
    congr 1
    ext t
    simp [b, Fin.prod_univ_add]
  have hm := sectionMaximumConjecture_proved (6 + m) (by omega) b hb
  change sectionIntegral b ≤ maxSectionValue (6 + m) at hm
  rw [hI, oneLarge_integral_scalar_one 6 (by norm_num)] at hm
  exact hm

theorem near_maximum_has_uniform_dominant_coordinate (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a)
    (hnear : maxSectionValue n - sectionIntegral a ≤ Real.pi / 2000) :
    ∃ k, (8 / 15 : ℝ) < (a k) ^ 2 := by
  by_contra h
  have hcap : ∀ k, (a k) ^ 2 ≤ 8 / 15 := by simpa using h
  have hI := integral_cap_eight_fifteenths a ha hcap
  have h6 := maxSectionValue_ge_six n hn
  have hmargin := six_dimensional_positive_margin
  linarith

/-- A dimension-free Euclidean quantitative FIRST structure reduction for n>=6.
It also improves the integral. This is not yet a reduction to the final orbit. -/
theorem uniform_near_maximum_vector_first_reduction (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a)
    (hnear : maxSectionValue n - sectionIntegral a ≤ Real.pi / 2000) :
    ∃ b : Fin n → ℝ, Admissible b ∧ (∀ i, b i ≠ 0) ∧
      (∃ k, ∀ i, i ≠ k → b i * b k < 0) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      Real.exp (-1) / 3600 *
        min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
          maxSectionValue n - sectionIntegral a := by
  obtain ⟨k, hk⟩ := near_maximum_has_uniform_dominant_coordinate n hn a ha hnear
  obtain ⟨b, hb, hbn, hbs, hI, hdist⟩ := near_maximum_vector_first_reduction_dominant
    n (by omega) a ha k (by linarith)
  refine ⟨b, hb, hbn, ⟨k, hbs⟩, hI, ?_⟩
  have hmin : 0 ≤ min (squaredDistance a b) (squaredDistance a (fun i => -b i)) := by
    apply le_min <;> exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC : Real.exp (-1) / 3600 ≤ Real.exp (-1) / 240 * (2 * (a k) ^ 2 - 1) := by
    nlinarith [mul_nonneg (Real.exp_pos (-1)).le (show 0 ≤ (a k) ^ 2 - 8 / 15 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hC hmin
  linarith

/-- The near-maximum theorem extends globally with the same coarse absolute
constant; away from the maximum the final candidate is an adequate comparator. -/
theorem uniform_global_vector_first_reduction (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ b : Fin n → ℝ, Admissible b ∧ (∀ i, b i ≠ 0) ∧
      (∃ k, ∀ i, i ≠ k → b i * b k < 0) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      Real.exp (-1) / 3600 *
        min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤
          maxSectionValue n - sectionIntegral a := by
  by_cases hnear : maxSectionValue n - sectionIntegral a ≤ Real.pi / 2000
  · exact uniform_near_maximum_vector_first_reduction n hn a ha hnear
  · let b := oneLarge n
    have hb : Admissible b := oneLarge_admissible n (by omega)
    let k : Fin n := ⟨n - 1, by omega⟩
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hkn : k.val + 1 = n := by dsimp [k]; omega
    have hk : b k < 0 := by
      dsimp [b]
      rw [oneLarge, ite_eq_left hkn]
      exact neg_neg_of_pos (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)))
    have hpos : ∀ i, i ≠ k → 0 < b i := by
      intro i hik
      have hnot : ¬i.val + 1 = n := by
        intro h
        apply hik
        apply Fin.ext
        dsimp [k]
        omega
      dsimp [b]
      rw [oneLarge, ite_eq_right hnot]
      exact inv_pos.2 (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith)))
    have hbn : ∀ i, b i ≠ 0 := by
      intro i
      by_cases hik : i = k
      · subst i; exact hk.ne
      · exact (hpos i hik).ne'
    have hI : sectionIntegral a ≤ sectionIntegral b := by
      have hh := sectionMaximumConjecture_proved n (by omega) a ha
      simpa [b, ite_eq_right (by omega : ¬n < 6)] using hh
    refine ⟨b, hb, hbn, ⟨k, fun i hik => mul_neg_of_pos_of_neg (hpos i hik) hk⟩, hI, ?_⟩
    have hdist : squaredDistance a b ≤ 4 := by
      calc
        squaredDistance a b ≤ ∑ i, (2 * (a i) ^ 2 + 2 * (b i) ^ 2) := by
          apply Finset.sum_le_sum
          intro i hi
          nlinarith [sq_nonneg (a i + b i)]
        _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha.2, hb.2]
          norm_num
    have hmin : min (squaredDistance a b) (squaredDistance a (fun i => -b i)) ≤ 4 :=
      (min_le_left _ _).trans hdist
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hmin (show 0 ≤ Real.exp (-1) / 3600 by positivity)
    have hpi := Real.pi_gt_three
    have hfar : Real.pi / 2000 < maxSectionValue n - sectionIntegral a := lt_of_not_ge hnear
    nlinarith

#print axioms integral_cap_eight_fifteenths
#print axioms near_maximum_has_uniform_dominant_coordinate
#print axioms uniform_near_maximum_vector_first_reduction
#print axioms uniform_global_vector_first_reduction

end SectionProof
