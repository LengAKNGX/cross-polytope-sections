module

public import SectionProof.TwoPositiveValues
public import SectionProof.PairVariationScalar

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def pairPerturb {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (e : ℝ) (r : Fin n) : ℝ :=
  a r + e * signedPair i j 1 r
noncomputable def pairCorrection {n : ℕ} (a : Fin n → ℝ) (s t : ℝ) : ℝ :=
  (t ^ 4 / (1 + s ^ 2 * t ^ 2) ^ 2) * sectionKernel a t

theorem pairPerturb_left {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (e : ℝ) :
    pairPerturb a i j e i = a i + e := by simp [pairPerturb, signedPair, hij]
theorem pairPerturb_right {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (e : ℝ) :
    pairPerturb a i j e j = a j - e := by simp [pairPerturb, signedPair, hij.symm, sub_eq_add_neg]
theorem pairPerturb_other {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) (e : ℝ)
    (r : Fin n) (hri : r ≠ i) (hrj : r ≠ j) : pairPerturb a i j e r = a r := by
  simp [pairPerturb, signedPair, hri, hrj]

theorem pairPerturb_sum {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) (i j : Fin n) (e : ℝ) :
    (∑ r, pairPerturb a i j e r) = 0 := by
  unfold pairPerturb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, signedPair_sum, ha.1]
  ring

theorem pairPerturb_norm {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j : Fin n) (hij : i ≠ j) (heq : a i = a j) (e : ℝ) :
    squaredNorm (pairPerturb a i j e) = 1 + 2 * e ^ 2 := by
  classical
  have hid (r : Fin n) : (a r + e * signedPair i j 1 r) ^ 2 =
      (a r) ^ 2 + 2 * e * (a r * signedPair i j 1 r) + e ^ 2 * (signedPair i j 1 r) ^ 2 := by ring
  have hdot : (∑ r, a r * signedPair i j 1 r) = a i - a j := by
    simp [signedPair, mul_sub, Finset.sum_sub_distrib]
  have hnorm : (∑ r, (signedPair i j 1 r) ^ 2) = 2 := by
    simpa [squaredNorm] using signedPair_norm i j hij 1
  unfold squaredNorm pairPerturb
  simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ha.2, hdot, heq, hnorm]
  ring

theorem sectionKernel_pair_decomposition {n : ℕ} (a : Fin n → ℝ) (i j : Fin n)
    (hij : i ≠ j) (t : ℝ) : sectionKernel a t =
    (1 + (a i) ^ 2 * t ^ 2)⁻¹ * (1 + (a j) ^ 2 * t ^ 2)⁻¹ *
      ∏ r ∈ (Finset.univ.erase i).erase j, (1 + (a r) ^ 2 * t ^ 2)⁻¹ := by
  simpa [concavityWeight] using concavityWeight_factor a i j hij 0 t

theorem sectionKernel_pair_ratio {n : ℕ} (a : Fin n → ℝ) (i j : Fin n)
    (hij : i ≠ j) (s : ℝ) (hi : a i = s) (hj : a j = s) (e t : ℝ) :
    sectionKernel (pairPerturb a i j e) t = sectionKernel a t *
      ((1 + s ^ 2 * t ^ 2) ^ 2 /
        ((1 + (s + e) ^ 2 * t ^ 2) * (1 + (s - e) ^ 2 * t ^ 2))) := by
  classical
  have hr : (∏ r ∈ (Finset.univ.erase i).erase j,
      (1 + (pairPerturb a i j e r) ^ 2 * t ^ 2)⁻¹) =
      ∏ r ∈ (Finset.univ.erase i).erase j, (1 + (a r) ^ 2 * t ^ 2)⁻¹ := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [pairPerturb_other a i j e r
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)]
  rw [sectionKernel_pair_decomposition (pairPerturb a i j e) i j hij,
    sectionKernel_pair_decomposition a i j hij, hr, pairPerturb_left a i j hij,
    pairPerturb_right a i j hij, hi, hj]
  field_simp

theorem sectionKernel_pair_lower {n : ℕ} (a : Fin n → ℝ) (i j : Fin n)
    (hij : i ≠ j) (s : ℝ) (hi : a i = s) (hj : a j = s) (e t : ℝ) :
    sectionKernel a t - 2 * e ^ 2 * profileIntegrand1 a s t - e ^ 4 * pairCorrection a s t ≤
      sectionKernel (pairPerturb a i j e) t := by
  let D := (1 + s ^ 2 * t ^ 2) ^ 2
  let E := (1 + (s + e) ^ 2 * t ^ 2) * (1 + (s - e) ^ 2 * t ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hexp : E - D = 2 * e ^ 2 * t ^ 2 * (1 - s ^ 2 * t ^ 2) + e ^ 4 * t ^ 4 := by
    dsimp [E, D]; ring
  calc
    _ = sectionKernel a t * (1 - (E - D) / D) := by
      rw [hexp]
      unfold profileIntegrand1 profileFactor1 pairCorrection
      dsimp [D]
      ring
    _ ≤ sectionKernel a t * (D / E) :=
      mul_le_mul_of_nonneg_left (reciprocal_quadratic_lower D E hD hE) (sectionKernel_pos a t).le
    _ = _ := (sectionKernel_pair_ratio a i j hij s hi hj e t).symm

theorem integrable_pairCorrection {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (s : ℝ) (hs : 0 < s) : Integrable (pairCorrection a s) := by
  have hc : Continuous (pairCorrection a s) := by
    apply Continuous.mul ?_ (continuous_sectionKernel a)
    fun_prop (disch := intros; positivity)
  apply ((integrable_sectionKernel a ha).const_mul ((1 / s ^ 2) ^ 2)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 2 / (1 + s ^ 2 * t ^ 2))
    (profile_rational_bound s s t hs le_rfl) 2
  have hh2 : t ^ 4 / (1 + s ^ 2 * t ^ 2) ^ 2 ≤ (1 / s ^ 2) ^ 2 := by
    simpa only [div_pow, ← pow_mul] using hh
  have hn : 0 ≤ pairCorrection a s t := by
    unfold pairCorrection
    exact mul_nonneg (by positivity) (sectionKernel_pos a t).le
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right hh2 (sectionKernel_pos a t).le

/-- An actual integral lower bound for a perturbation of two equal coordinates. -/
theorem sectionIntegral_pair_lower {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j : Fin n) (hij : i ≠ j) (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (hak : a k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hi : a i = s) (hj : a j = s) (e : ℝ) :
    sectionIntegral a - 2 * e ^ 2 * (∫ t in Ioi (0 : ℝ), profileIntegrand1 a s t) -
      e ^ 4 * (∫ t in Ioi (0 : ℝ), pairCorrection a s t) ≤ sectionIntegral (pairPerturb a i j e) := by
  have h0 := (integrable_sectionKernel a ha).integrableOn (s := Ioi (0 : ℝ))
  have h1 := (integrable_profileIntegrand1 a ha s hs).integrableOn (s := Ioi (0 : ℝ))
  have hB := (integrable_pairCorrection a ha s hs).integrableOn (s := Ioi (0 : ℝ))
  have hp := (integrable_sectionKernel_of_nonzero (pairPerturb a i j e) k
    (by rwa [pairPerturb_other a i j e k hki hkj])).integrableOn (s := Ioi (0 : ℝ))
  have h01 : IntegrableOn (fun t => sectionKernel a t - 2 * e ^ 2 * profileIntegrand1 a s t) (Ioi 0) :=
    h0.sub (h1.const_mul (2 * e ^ 2))
  have h012 : IntegrableOn (fun t => sectionKernel a t - 2 * e ^ 2 * profileIntegrand1 a s t -
      e ^ 4 * pairCorrection a s t) (Ioi 0) := h01.sub (hB.const_mul (e ^ 4))
  have hh := integral_mono h012 hp (fun t => sectionKernel_pair_lower a i j hij s hi hj e t)
  rw [integral_sub h01 (hB.const_mul _), integral_sub h0 (h1.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  exact hh

#print axioms sectionIntegral_pair_lower

end SectionProof


