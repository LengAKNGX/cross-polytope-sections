module

public import SectionProof.PairEscapeFamily

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def boundaryParameterVector (n : ℕ) (j k : Fin n) (e : ℝ) (i : Fin n) : ℝ :=
  if i = k then -(1 + (((n - 2 : ℕ) : ℝ)) * e) / Real.sqrt (rescaledDenominator (n - 2) e)
  else if i = j then 1 / Real.sqrt (rescaledDenominator (n - 2) e)
  else e / Real.sqrt (rescaledDenominator (n - 2) e)

theorem continuous_boundaryParameterVector (n : ℕ) (j k : Fin n) :
    Continuous (boundaryParameterVector n j k) := by
  have hden : Continuous (fun e : ℝ => Real.sqrt (rescaledDenominator (n - 2) e)) := by
    unfold rescaledDenominator
    fun_prop
  have hdenne (e : ℝ) : Real.sqrt (rescaledDenominator (n - 2) e) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    unfold rescaledDenominator
    positivity
  apply continuous_pi
  intro i
  unfold boundaryParameterVector
  split_ifs <;> exact Continuous.div₀ (by fun_prop) hden hdenne

theorem boundaryParameterVector_zero (n : ℕ) (j k : Fin n) (hjk : j ≠ k) :
    boundaryParameterVector n j k 0 = signedPair j k (Real.sqrt 2)⁻¹ := by
  classical
  funext i
  by_cases hik : i = k
  · subst i; norm_num [boundaryParameterVector, rescaledDenominator, signedPair, hjk.symm, div_eq_mul_inv]
  · by_cases hij : i = j
    · subst i; norm_num [boundaryParameterVector, rescaledDenominator, signedPair, hjk, div_eq_mul_inv]
    · simp [boundaryParameterVector, rescaledDenominator, signedPair, hik, hij]

theorem singleParameterVector_boundary (n : ℕ) (hn : 2 ≤ n) (j k : Fin n)
    (tau : ℝ) (htau : 0 < tau) :
    singleParameterVector n j k tau = boundaryParameterVector n j k tau⁻¹ := by
  have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  have hD : normalDenominator n tau = tau ^ 2 * rescaledDenominator (n - 2) tau⁻¹ := by
    unfold normalDenominator rescaledDenominator
    rw [hm]
    field_simp
  have hroot : Real.sqrt (normalDenominator n tau) = tau * Real.sqrt (rescaledDenominator (n - 2) tau⁻¹) := by
    rw [hD, Real.sqrt_mul (sq_nonneg tau), Real.sqrt_sq_eq_abs, abs_of_pos htau]
  funext i
  unfold singleParameterVector boundaryParameterVector
  rw [hroot]
  simp only [← hm]
  split_ifs <;> field_simp

theorem singleParameterVector_tendsto_pair (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) (hjk : j ≠ k) :
    Tendsto (fun tau : ℝ => singleParameterVector n j k tau) atTop
      (𝓝 (signedPair j k (Real.sqrt 2)⁻¹)) := by
  have hi : Tendsto (fun tau : ℝ => tau⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, id_eq] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id
  have hh := (continuous_boundaryParameterVector n j k).continuousAt.tendsto.comp hi
  rw [boundaryParameterVector_zero n j k hjk] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with tau htau
  exact (singleParameterVector_boundary n hn j k tau (by linarith)).symm

/-- At n>=8 a genuine feasible curve approaches the pair candidate from strictly higher values. -/
theorem pair_not_local_maximum (n : ℕ) (hn : 8 ≤ n) (j k : Fin n) (hjk : j ≠ k) :
    ¬ IsLocalMaxOn (fun a : Fin n → ℝ => sectionIntegral a) {a | Admissible a}
      (signedPair j k (Real.sqrt 2)⁻¹) := by
  have hn2 : 2 ≤ n := by omega
  intro hlocal
  have hpath : Tendsto (fun tau : ℝ => singleParameterVector n j k tau) atTop
      (𝓝[{a | Admissible a}] (signedPair j k (Real.sqrt 2)⁻¹)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨singleParameterVector_tendsto_pair n hn2 j k hjk, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with tau htau
    exact singleParameterVector_admissible n hn2 j k hjk tau htau
  have hevent := hpath.eventually hlocal
  change ∀ᶠ tau : ℝ in atTop, sectionIntegral (singleParameterVector n j k tau) ≤
    sectionIntegral (signedPair j k (Real.sqrt 2)⁻¹) at hevent
  obtain ⟨tau, hupper, htau⟩ := (hevent.and (eventually_ge_atTop (1 : ℝ))).exists
  have hpair : sectionIntegral (signedPair j k (Real.sqrt 2)⁻¹) = pairEndpointValue :=
    (pairOrbit_integral hn2 _ ⟨j, k, hjk, rfl⟩).trans (twoCoordinate_integral_value n hn2)
  rw [hpair, singleParameterVector_integral hn2 j k hjk tau htau] at hupper
  exact not_lt_of_ge hupper (scalar_above_pair (n - 2) (by omega) tau htau)

theorem pairOrbit_not_local_maximum (n : ℕ) (hn : 8 ≤ n) (a : Fin n → ℝ) (ho : PairOrbit a) :
    ¬ IsLocalMaxOn (fun b : Fin n → ℝ => sectionIntegral b) {b | Admissible b} a := by
  obtain ⟨j, k, hjk, rfl⟩ := ho
  exact pair_not_local_maximum n hn j k hjk

#print axioms singleParameterVector_tendsto_pair
#print axioms pair_not_local_maximum

end SectionProof


