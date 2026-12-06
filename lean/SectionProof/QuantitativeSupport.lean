module

public import SectionProof.AbstractSupportReduction
public import SectionProof.QualitativeStability
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

/-- A useful elementary remainder in log x <= x-1 on (0,2]. -/
theorem log_support_quadratic (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2) :
    Real.log r + (r - 1) ^ 2 / 6 ≤ r - 1 := by
  have hs := Real.sq_sqrt hr.le
  have hs0 := Real.sqrt_nonneg r
  have hsU : Real.sqrt r ≤ 3 / 2 := by nlinarith
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hr)
  rw [Real.log_sqrt hr.le] at hl
  have hid : (r - 1) ^ 2 = (Real.sqrt r - 1) ^ 2 * (r + 1 + 2 * Real.sqrt r) := by
    nlinarith [sq_nonneg (r - 1 - (Real.sqrt r - 1) * (Real.sqrt r + 1))]
  have hcoeff : r + 1 + 2 * Real.sqrt r ≤ 6 := by linarith
  have hq : (r - 1) ^ 2 ≤ 6 * (Real.sqrt r - 1) ^ 2 := by
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (sq_nonneg (Real.sqrt r - 1))]
  nlinarith

theorem inverse_product_support_quadratic {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hr2 : ∀ i, r i ≤ 2) :
    1 - (∑ i, (r i - 1)) + (∑ i, (r i - 1) ^ 2) / 6 ≤ (∏ i, r i)⁻¹ := by
  classical
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    log_support_quadratic (r i) (hr i) (hr2 i))
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hs
  have hl : Real.log (∏ i, r i) = ∑ i, Real.log (r i) :=
    Real.log_prod (fun i _ => (hr i).ne')
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, hl] at hi
  linarith

noncomputable def squaredCoefficientDistance {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∑ i, ((b i) ^ 2 - (a i) ^ 2) ^ 2

theorem admissible_coordinate_sq_le_one {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) (i : Fin n) : (a i) ^ 2 ≤ 1 := by
  have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    sq_nonneg (a j)) (Finset.mem_univ i)
  simpa [ha.2] using hh

theorem sectionKernel_lower_on_unit_interval {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-1) ≤ sectionKernel a t := by
  classical
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hp : (∏ i, (1 + (a i) ^ 2 * t ^ 2)) ≤
      ∏ i, Real.exp ((a i) ^ 2 * t ^ 2) := by
    apply Finset.prod_le_prod₀
    · intro i hi; positivity
    · intro i hi; simpa [add_comm] using Real.add_one_le_exp ((a i) ^ 2 * t ^ 2)
  have he : (∏ i, Real.exp ((a i) ^ 2 * t ^ 2)) = Real.exp (t ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_mul, ha.2, one_mul]
  rw [he] at hp
  have hprod : (∏ i, (1 + (a i) ^ 2 * t ^ 2)) ≤ Real.exp 1 :=
    hp.trans (Real.exp_le_exp.mpr ht2)
  have hpos : 0 < ∏ i, (1 + (a i) ^ 2 * t ^ 2) := by positivity
  have hinv := one_div_le_one_div_of_le hpos hprod
  simpa [sectionKernel, Finset.prod_inv_distrib, Real.exp_neg, one_div] using hinv

theorem sectionKernel_support_quadratic {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-1) / 24 * t ^ 4 * squaredCoefficientDistance a b ≤
      sectionKernel b t - supportKernel a b t := by
  classical
  let r := fun i : Fin n => (1 + (b i) ^ 2 * t ^ 2) / (1 + (a i) ^ 2 * t ^ 2)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hD (x : Fin n → ℝ) (hx : Admissible x) (i : Fin n) :
      1 + (x i) ^ 2 * t ^ 2 ≤ 2 := by
    have hc := admissible_coordinate_sq_le_one x hx i
    have hh := mul_le_mul hc ht2 (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; positivity
  have hr2 : ∀ i, r i ≤ 2 := by
    intro i
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hD b hb i, mul_nonneg (sq_nonneg (a i)) (sq_nonneg t)]
  have he : sectionKernel a t * (∏ i, r i)⁻¹ = sectionKernel b t := by
    dsimp [r, sectionKernel]
    simp only [Finset.prod_div_distrib, Finset.prod_inv_distrib]
    have hpa : (∏ i, (1 + (a i) ^ 2 * t ^ 2)) ≠ 0 := by positivity
    have hpb : (∏ i, (1 + (b i) ^ 2 * t ^ 2)) ≠ 0 := by positivity
    field_simp
    simp [mul_comm]
  have hrid (i : Fin n) : r i - 1 =
      ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2) := by
    dsimp [r]
    have hd : 1 + (a i) ^ 2 * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hs : (∑ i, (r i - 1)) =
      ∑ i, ((b i) ^ 2 - (a i) ^ 2) * t ^ 2 / (1 + (a i) ^ 2 * t ^ 2) := by
    exact Finset.sum_congr rfl (fun i _ => hrid i)
  have hq : t ^ 4 / 4 * squaredCoefficientDistance a b ≤ ∑ i, (r i - 1) ^ 2 := by
    unfold squaredCoefficientDistance
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [hrid, div_pow]
    apply (le_div_iff₀ (by positivity : 0 < (1 + (a i) ^ 2 * t ^ 2) ^ 2)).2
    have hd2 : (1 + (a i) ^ 2 * t ^ 2) ^ 2 ≤ 4 := by
      nlinarith [hD a ha i, mul_nonneg (sq_nonneg (a i)) (sq_nonneg t)]
    have hp := mul_le_mul_of_nonneg_left hd2
      (show 0 ≤ t ^ 4 * ((b i) ^ 2 - (a i) ^ 2) ^ 2 by positivity)
    nlinarith [sq_nonneg (((b i) ^ 2 - (a i) ^ 2) * t ^ 2)]
  have hprod := inverse_product_support_quadratic r hr hr2
  have hk := sectionKernel_lower_on_unit_interval a ha t ht0 ht1
  have hdist0 : 0 ≤ squaredCoefficientDistance a b :=
    Finset.sum_nonneg (fun i _ => sq_nonneg ((b i) ^ 2 - (a i) ^ 2))
  have hk0 : 0 ≤ sectionKernel a t := (sectionKernel_pos a t).le
  have hg : sectionKernel a t / 6 * (∑ i, (r i - 1) ^ 2) ≤
      sectionKernel b t - supportKernel a b t := by
    have hh := mul_le_mul_of_nonneg_left hprod (sectionKernel_pos a t).le
    rw [he] at hh
    rw [supportKernel_eq, ← hs]
    nlinarith
  calc
    Real.exp (-1) / 24 * t ^ 4 * squaredCoefficientDistance a b =
        Real.exp (-1) / 6 * (t ^ 4 / 4 * squaredCoefficientDistance a b) := by ring
    _ ≤ sectionKernel a t / 6 * (∑ i, (r i - 1) ^ 2) := by
      apply mul_le_mul (by linarith : Real.exp (-1) / 6 ≤ sectionKernel a t / 6) hq
      · positivity
      · positivity
    _ ≤ _ := hg

/-- Dimension-free quantitative supporting inequality for the actual original integral.
The metric here is the squared Euclidean distance between coordinate-square vectors. -/
theorem sectionIntegral_support_quadratic {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b) :
    sectionIntegral a + diagonalForm (sectionGradient a) b -
      diagonalForm (sectionGradient a) a +
      Real.exp (-1) / 120 * squaredCoefficientDistance a b ≤ sectionIntegral b := by
  let g : ℝ → ℝ := fun t => sectionKernel b t - supportKernel a b t
  have hg : IntegrableOn g (Ioi 0) :=
    (integrable_sectionKernel b hb).integrableOn.sub (integrable_supportKernel a b ha).integrableOn
  have hgn : ∀ t, 0 ≤ g t := by
    intro t
    dsimp [g]
    rw [supportKernel_eq]
    exact sub_nonneg.mpr (sectionKernel_support a b t)
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ ht => ht.1
  let c : ℝ := Real.exp (-1) / 24 * squaredCoefficientDistance a b
  have hci : IntegrableOn (fun t : ℝ => c * t ^ 4) (Ioc 0 1) :=
    ((continuous_const.mul (continuous_id.pow 4)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hsmall := setIntegral_mono_on hci (hg.mono_set hsub) measurableSet_Ioc
    (fun t ht => by
      dsimp [c, g]
      have hh := sectionKernel_support_quadratic a b ha hb t ht.1.le ht.2
      nlinarith [hh])
  have hlarge := setIntegral_mono_set hg (Filter.Eventually.of_forall hgn)
    (Filter.Eventually.of_forall hsub)
  have hvalue : (∫ t in Ioc (0 : ℝ) 1, c * t ^ 4) = c / 5 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [hvalue] at hsmall
  have hid : (∫ t in Ioi (0 : ℝ), g t) = sectionIntegral b -
      (sectionIntegral a + diagonalForm (sectionGradient a) b -
        diagonalForm (sectionGradient a) a) := by
    dsimp [g]
    rw [integral_sub (integrable_sectionKernel b hb).integrableOn
      (integrable_supportKernel a b ha).integrableOn, integral_supportKernel a b ha]
    change sectionIntegral b -
      (sectionIntegral a + ∑ i, sectionGradient a i * ((b i) ^ 2 - (a i) ^ 2)) = _
    simp [diagonalForm, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hid] at hlarge
  dsimp [c] at hsmall
  linarith

/-- A near maximum is close in coordinate-square distance to any improving
Rayleigh vector, with an absolute explicit constant. -/
theorem near_maximum_rayleigh_square_control {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b) (M : ℝ) (hM : sectionIntegral b ≤ M)
    (hQ : diagonalForm (sectionGradient a) a ≤ diagonalForm (sectionGradient a) b) :
    Real.exp (-1) / 120 * squaredCoefficientDistance a b ≤ M - sectionIntegral a := by
  linarith [sectionIntegral_support_quadratic a b ha hb]

theorem unique_top_rayleigh_signs {n : ℕ} (w b : Fin n → ℝ)
    (hb : Admissible b)
    (hm : ∀ c : Fin n → ℝ, Admissible c → diagonalForm w c ≤ diagonalForm w b)
    (k : Fin n) (htop : ∀ i, i ≠ k → w i < w k) :
    (∀ i, b i ≠ 0) ∧ (∀ i, i ≠ k → b i * b k < 0) := by
  let L := diagonalForm w b
  have hLtop : L < w k := diagonalForm_lt_unique_top w b hb k htop
  have hother : ∀ i, i ≠ k → w i < L := by
    intro i hik
    have hh := pair_rayleigh_bound w b hb hm k i hik.symm
    linarith
  have hstat := quadratic_stationarity w b hb hm
  have hbk : b k ≠ 0 := by
    intro hk
    obtain ⟨r, hr⟩ := admissible_has_nonzero b hb
    have hrk : r ≠ k := by intro h; exact hr (h ▸ hk)
    have hs := hstat r k
    rw [hk, mul_zero] at hs
    have hn : w r - L ≠ 0 := (sub_neg.mpr (hother r hrk)).ne
    exact hr ((mul_eq_zero.mp hs).resolve_left hn)
  have hsign : ∀ i, i ≠ k → b i * b k < 0 := by
    intro i hik
    have he : (w i - L) * (b i * b k) = (w k - L) * (b k) ^ 2 := by
      calc
        _ = ((w i - L) * b i) * b k := by ring
        _ = ((w k - L) * b k) * b k := by rw [hstat i k]
        _ = _ := by ring
    have hp : 0 < (w i - L) * (b i * b k) := by
      rw [he]
      exact mul_pos (sub_pos.mpr hLtop) (sq_pos_of_ne_zero hbk)
    have hn : w i - L < 0 := sub_neg.mpr (hother i hik)
    rcases mul_pos_iff.mp hp with h | h
    · exact False.elim ((not_lt_of_gt hn) h.1)
    · exact h.2
  refine ⟨?_, hsign⟩
  intro i
  by_cases hik : i = k
  · simpa [hik] using hbk
  · intro hz
    have hh := hsign i hik
    rw [hz, zero_mul] at hh
    exact lt_irrefl 0 hh

theorem exists_structured_rayleigh_maximizer (n : ℕ) (hn : 2 ≤ n) (w : Fin n → ℝ) :
    ∃ b : Fin n → ℝ, Admissible b ∧
      (∀ c : Fin n → ℝ, Admissible c → diagonalForm w c ≤ diagonalForm w b) ∧
      ((∃ i j, i ≠ j ∧ (b i) ^ 2 = 1 / 2 ∧ (b j) ^ 2 = 1 / 2 ∧
        (∀ l, l ≠ i → l ≠ j → b l = 0)) ∨
        (∃ k, (∀ i, b i ≠ 0) ∧ (∀ i, i ≠ k → b i * b k < 0))) := by
  classical
  have hc : Continuous (fun b : Fin n → ℝ => diagonalForm w b) := by
    unfold diagonalForm
    fun_prop
  obtain ⟨b, hb, hm⟩ := (isCompact_admissible n).exists_isMaxOn
    (admissible_nonempty n hn) hc.continuousOn
  obtain ⟨r, hr⟩ := admissible_has_nonzero b hb
  obtain ⟨k, _, htop⟩ := Finset.exists_max_image Finset.univ w ⟨r, Finset.mem_univ r⟩
  have ht : ∀ i, w i ≤ w k := fun i => htop i (Finset.mem_univ i)
  by_cases hrep : ∃ j, j ≠ k ∧ w j = w k
  · obtain ⟨j, hjk, heq⟩ := hrep
    let c : ℝ := (Real.sqrt 2)⁻¹
    have hc2 : c ^ 2 = 1 / 2 := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    let d := signedPair k j c
    have hd : Admissible d := by
      constructor
      · exact signedPair_sum k j c
      · change squaredNorm (signedPair k j c) = 1
        rw [signedPair_norm k j hjk.symm, hc2]
        norm_num
    have hform : diagonalForm w d = w k := by
      dsimp [d]
      rw [signedPair_form w k j hjk.symm, hc2, heq]
      ring
    refine ⟨d, hd, ?_, Or.inl ⟨k, j, hjk.symm, ?_, ?_, ?_⟩⟩
    · intro x hx
      rw [hform]
      exact diagonalForm_le_top w x hx k ht
    · simp [d, signedPair, hjk.symm, hc2]
    · simp [d, signedPair, hjk, hc2]
    · intro l hlk hlj
      simp [d, signedPair, hlk, hlj]
  · have hu : ∀ i, i ≠ k → w i < w k := by
      intro i hik
      exact lt_of_le_of_ne (ht i) (by intro h; exact hrep ⟨i, hik, h⟩)
    exact ⟨b, hb, hm, Or.inr ⟨k, unique_top_rayleigh_signs w b hb hm k hu⟩⟩

/-- Quantitative first reduction for every near-maximizer. This controls squares,
not a Euclidean distance to the final extremizer orbit or to the one-parameter curve. -/
theorem near_maximum_quantitative_first_reduction (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ b : Fin n → ℝ, Admissible b ∧
      ((∃ i j, i ≠ j ∧ (b i) ^ 2 = 1 / 2 ∧ (b j) ^ 2 = 1 / 2 ∧
        (∀ l, l ≠ i → l ≠ j → b l = 0)) ∨
        (∃ k, (∀ i, b i ≠ 0) ∧ (∀ i, i ≠ k → b i * b k < 0))) ∧
      Real.exp (-1) / 120 * squaredCoefficientDistance a b ≤
        maxSectionValue n - sectionIntegral a := by
  obtain ⟨b, hb, hm, hs⟩ := exists_structured_rayleigh_maximizer n hn (sectionGradient a)
  refine ⟨b, hb, hs, ?_⟩
  apply near_maximum_rayleigh_square_control a b ha hb (maxSectionValue n)
  · exact sectionMaximumConjecture_proved n hn b hb
  · exact hm a ha

#print axioms sectionIntegral_support_quadratic
#print axioms near_maximum_quantitative_first_reduction

end SectionProof
