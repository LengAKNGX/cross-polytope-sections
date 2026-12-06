module

public import SectionProof.ProfileIntegrals
public import SectionProof.ConcavityKernel
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem profileIntegrand2_factor {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) :
    profileIntegrand2 a c t = -2 * c * (concavityKernel c t * concavityWeight a c t) := by
  unfold profileIntegrand2 profileFactor2 concavityKernel concavityWeight
  have hD : (1 + c ^ 2 * t ^ 2) ≠ 0 := by positivity
  field_simp

theorem integral_profileIntegrand2_neg {n : ℕ} (a : Fin n → ℝ)
    (j k : Fin n) (hjk : j ≠ k) (c : ℝ) (hc : 0 < c)
    (hj : c ^ 2 ≤ (a j) ^ 2) (hk : c ^ 2 ≤ (a k) ^ 2) :
    (∫ t in Ioi (0 : ℝ), profileIntegrand2 a c t) < 0 := by
  simp_rw [profileIntegrand2_factor]
  rw [integral_const_mul]
  exact mul_neg_of_neg_of_pos (by linarith) (concavity_weighted_integral_pos a j k hjk c hc hj hk)

theorem stationaryProfile_deriv2_neg {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (j k : Fin n) (hjk : j ≠ k) (c : ℝ) (hc : 0 < c)
    (hj : c ^ 2 ≤ (a j) ^ 2) (hk : c ^ 2 ≤ (a k) ^ 2) :
    deriv (deriv (stationaryProfile a)) c < 0 := by
  have he : deriv (stationaryProfile a) =ᶠ[𝓝 c] profileDerivative a := by
    filter_upwards [Ioi_mem_nhds hc] with x hx
    exact (hasDerivAt_stationaryProfile a ha x hx).deriv
  rw [he.deriv_eq, (hasDerivAt_profileDerivative a ha c hc).deriv]
  exact integral_profileIntegrand2_neg a j k hjk c hc hj hk

/-- Genuine strict concavity of the actual improper-integral profile. -/
theorem strictConcaveOn_stationaryProfile {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (j k : Fin n) (hjk : j ≠ k) (s : ℝ) (hs : 0 < s)
    (hj : s ^ 2 ≤ (a j) ^ 2) (hk : s ^ 2 ≤ (a k) ^ 2) :
    StrictConcaveOn ℝ (Ioc 0 s) (stationaryProfile a) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioc 0 s)
  · intro c hc
    exact (hasDerivAt_stationaryProfile a ha c hc.1).continuousAt.continuousWithinAt
  · intro c hc
    have hcs := sq_le_sq₀ hc.1.le hs.le |>.2 hc.2
    exact stationaryProfile_deriv2_neg a ha j k hjk c hc.1 (hcs.trans hj) (hcs.trans hk)

/-- Strict concavity rules out three equal levels, including interval endpoints. -/
theorem strictConcave_no_three_equal {f : ℝ → ℝ} {D : Set ℝ}
    (hf : StrictConcaveOn ℝ D f) (r s t : ℝ) (hr : r ∈ D) (ht : t ∈ D)
    (hrs : r < s) (hst : s < t) (he1 : f r = f s) (he2 : f s = f t) : False := by
  have hh := hf.lt_on_openSegment hr ht (ne_of_lt (hrs.trans hst))
    (Ioo_subset_openSegment (𝕜 := ℝ) ⟨hrs, hst⟩)
  rw [he1, ← he2, min_self] at hh
  exact lt_irrefl _ hh

theorem stationaryProfile_larger_root_deriv_neg {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (j k : Fin n) (hjk : j ≠ k) (s : ℝ) (hs : 0 < s)
    (hj : s ^ 2 ≤ (a j) ^ 2) (hk : s ^ 2 ≤ (a k) ^ 2)
    (r : ℝ) (hr : 0 < r) (hrs : r < s)
    (heq : stationaryProfile a r = stationaryProfile a s) : profileDerivative a s < 0 := by
  have hf := strictConcaveOn_stationaryProfile a ha j k hjk s hs hj hk
  have hh := hf.lt_slope_of_hasDerivAt (show r ∈ Ioc 0 s from ⟨hr, hrs.le⟩)
    (show s ∈ Ioc 0 s from ⟨hs, le_rfl⟩) hrs (hasDerivAt_stationaryProfile a ha s hs)
  simpa [slope, heq] using hh

#print axioms strictConcaveOn_stationaryProfile
#print axioms stationaryProfile_larger_root_deriv_neg

end SectionProof

