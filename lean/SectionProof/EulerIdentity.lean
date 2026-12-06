module

public import SectionProof.MaxExistence

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem sectionKernel_scaling {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) :
    sectionKernel (fun i => c * a i) t = sectionKernel a (c * t) := by
  unfold sectionKernel
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  ring

theorem sectionIntegral_scaling {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    sectionIntegral (fun i => c * a i) = c⁻¹ * sectionIntegral a := by
  change (∫ t in Ioi (0 : ℝ), sectionKernel (fun i => c * a i) t) =
    c⁻¹ * ∫ t in Ioi (0 : ℝ), sectionKernel a t
  simp_rw [sectionKernel_scaling]
  simpa using integral_comp_mul_left_Ioi (sectionKernel a) 0 hc

theorem sectionIntegral_scaled_support {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) :
    sectionIntegral a + (c ^ 2 - 1) * diagonalForm (sectionGradient a) a ≤
      sectionIntegral (fun i => c * a i) := by
  obtain ⟨i, hi⟩ := admissible_has_nonzero a ha
  have hb : Integrable (sectionKernel (fun i => c * a i)) :=
    integrable_sectionKernel_of_nonzero _ i (mul_ne_zero hc.ne' hi)
  have hs : (∫ t in Ioi (0 : ℝ), supportKernel a (fun i => c * a i) t) ≤
      sectionIntegral (fun i => c * a i) := by
    apply integral_mono (integrable_supportKernel a _ ha).integrableOn hb.integrableOn
    intro t
    rw [supportKernel_eq]
    exact sectionKernel_support a (fun i => c * a i) t
  rw [integral_supportKernel a _ ha] at hs
  have he : (∑ i, sectionGradient a i * ((c * a i) ^ 2 - (a i) ^ 2)) =
      (c ^ 2 - 1) * diagonalForm (sectionGradient a) a := by
    unfold diagonalForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rwa [he] at hs

/-- Euler identity from exact homogeneity and the proved support inequality.
No exchange of parameter derivatives and improper integrals is needed. -/
theorem sectionGradient_euler {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    diagonalForm (sectionGradient a) a = -(sectionIntegral a) / 2 := by
  let J := sectionIntegral a
  let L := diagonalForm (sectionGradient a) a
  have hs (c : ℝ) (hc : 0 < c) : J + (c ^ 2 - 1) * L ≤ J / c := by
    have hh := sectionIntegral_scaled_support a ha c hc
    rw [sectionIntegral_scaling a c hc] at hh
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hm : IsLocalMin (fun c : ℝ => J / c - J - (c ^ 2 - 1) * L) 1 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with c hc
    have hh := hs c hc
    simp only [div_one, sub_self, one_pow, zero_mul]
    linarith
  have hd : HasDerivAt (fun c : ℝ => J / c - J - (c ^ 2 - 1) * L) (-J - 2 * L) 1 := by
    convert ((((hasDerivAt_const (1 : ℝ) J).fun_div (hasDerivAt_id 1) (by norm_num)).fun_sub
      (hasDerivAt_const 1 J)).fun_sub
      ((((hasDerivAt_id (1 : ℝ)).fun_pow 2).fun_sub (hasDerivAt_const 1 (1 : ℝ))).mul_const L))
      using 1 <;> norm_num
  have hh := hm.hasDerivAt_eq_zero hd
  dsimp [J, L] at hh
  linarith

#print axioms sectionIntegral_scaling
#print axioms sectionGradient_euler

end SectionProof
