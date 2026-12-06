module

public import SectionProof.GradientSupport

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem integral_Ioi_pos_of_pos {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hp : ∀ t, 0 < t → 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  apply (integral_pos_iff_support_of_nonneg_ae hae hf).2
  have hs : Ioi (0 : ℝ) ⊆ Function.support f := by
    intro t ht
    exact (hp t ht).ne'
  have hm := measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) hs
  have hpos : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) := by simp
  exact hpos.trans_le hm

theorem integral_Ioi_lt_of_lt {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hp : ∀ t, 0 < t → f t < g t) :
    (∫ t in Ioi (0 : ℝ), f t) < ∫ t in Ioi (0 : ℝ), g t := by
  have hh := integral_Ioi_pos_of_pos (hg.sub hf) (fun t ht => sub_pos.mpr (hp t ht))
  change 0 < ∫ t in Ioi (0 : ℝ), g t - f t at hh
  rw [integral_sub hg hf] at hh
  linarith

theorem sectionIntegral_support_strict {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b)
    (hd : ∃ i, (b i) ^ 2 ≠ (a i) ^ 2) :
    sectionIntegral a + ∑ i, sectionGradient a i * ((b i) ^ 2 - (a i) ^ 2) <
      sectionIntegral b := by
  rw [← integral_supportKernel a b ha]
  apply integral_Ioi_lt_of_lt (integrable_supportKernel a b ha).integrableOn
    (integrable_sectionKernel b hb).integrableOn
  intro t ht
  rw [supportKernel_eq]
  exact sectionKernel_support_strict a b t ht hd

/-- At an actual maximum, a quadratic tie forces identical squared coordinates. -/
theorem maximal_square_eq_of_gradient_tie {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a)
    (b : Fin n → ℝ) (hb : Admissible b)
    (htie : (∑ i, sectionGradient a i * (b i) ^ 2) =
      ∑ i, sectionGradient a i * (a i) ^ 2) :
    ∀ i, (b i) ^ 2 = (a i) ^ 2 := by
  by_contra hh
  have hd : ∃ i, (b i) ^ 2 ≠ (a i) ^ 2 := by simpa using hh
  have hs := sectionIntegral_support_strict a b ha hb hd
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hs
  linarith [hmax b hb]

theorem sectionGradient_strict_mono {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) (i j : Fin n) (hij : (a i) ^ 2 < (a j) ^ 2) :
    sectionGradient a i < sectionGradient a j := by
  unfold sectionGradient
  apply neg_lt_neg
  apply integral_Ioi_lt_of_lt (integrable_sectionWeight a ha j).integrableOn
    (integrable_sectionWeight a ha i).integrableOn
  intro t ht
  unfold sectionWeight
  apply div_lt_div_of_pos_left
  · exact mul_pos (sq_pos_of_pos ht) (sectionKernel_pos a t)
  · positivity
  · nlinarith [mul_lt_mul_of_pos_right hij (sq_pos_of_pos ht)]

theorem sectionGradient_eq_of_sq_eq {n : ℕ} (a : Fin n → ℝ)
    (i j : Fin n) (hij : (a i) ^ 2 = (a j) ^ 2) :
    sectionGradient a i = sectionGradient a j := by
  unfold sectionGradient sectionWeight
  simp only [hij]

theorem sectionGradient_lt_iff {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j : Fin n) : sectionGradient a i < sectionGradient a j ↔ (a i) ^ 2 < (a j) ^ 2 := by
  constructor
  · intro h
    by_contra hh
    rcases lt_or_eq_of_le (le_of_not_gt hh) with hlt | heq
    · exact (not_lt_of_gt (sectionGradient_strict_mono a ha j i hlt)) h
    · exact (ne_of_lt h) (sectionGradient_eq_of_sq_eq a i j heq.symm)
  · exact sectionGradient_strict_mono a ha i j

theorem sectionGradient_le_iff {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j : Fin n) : sectionGradient a i ≤ sectionGradient a j ↔ (a i) ^ 2 ≤ (a j) ^ 2 := by
  rw [← not_lt, ← not_lt, sectionGradient_lt_iff a ha j i]

#print axioms sectionIntegral_support_strict
#print axioms maximal_square_eq_of_gradient_tie
#print axioms sectionGradient_lt_iff

end SectionProof

