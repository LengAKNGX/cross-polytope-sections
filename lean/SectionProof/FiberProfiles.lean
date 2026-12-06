module

public import SectionProof.FiberExistence

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

/-- The profile for the two fiber multipliers. The linear term differs from
the global-sphere profile, but its second derivative is unchanged. -/
noncomputable def fiberProfile {n : ℕ} (a : Fin n → ℝ) (L c : ℝ) : ℝ :=
  stationaryProfile a c + (L + sectionIntegral a / 2) * c

theorem fiberProfile_integral {n : ℕ} (a : Fin n → ℝ) (L c : ℝ) :
    fiberProfile a L c = c *
      ((∫ t in Ioi (0 : ℝ), t ^ 2 * sectionKernel a t / (1 + c ^ 2 * t ^ 2)) + L) := by
  unfold fiberProfile stationaryProfile
  ring

theorem fiberProfile_coordinate {n : ℕ} (a : Fin n → ℝ) (L : ℝ) (i : Fin n) :
    fiberProfile a L (a i) = -(sectionGradient a i - L) * a i := by
  rw [fiberProfile_integral]
  unfold sectionGradient sectionWeight
  ring

theorem hasDerivAt_fiberProfile {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (L c : ℝ) (hc : 0 < c) :
    HasDerivAt (fiberProfile a L)
      (profileDerivative a c + L + sectionIntegral a / 2) c := by
  convert (hasDerivAt_stationaryProfile a ha c hc).fun_add
    ((hasDerivAt_id c).const_mul (L + sectionIntegral a / 2)) using 1
  · ext x; rfl
  · ring

theorem strictConcaveOn_fiberProfile {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (j k : Fin n) (hjk : j ≠ k) (s L : ℝ) (hs : 0 < s)
    (hj : s ^ 2 ≤ (a j) ^ 2) (hk : s ^ 2 ≤ (a k) ^ 2) :
    StrictConcaveOn ℝ (Ioc 0 s) (fiberProfile a L) := by
  have hlin : ConcaveOn ℝ (Ioc 0 s) (fun c : ℝ => (L + sectionIntegral a / 2) * c) := by
    refine ⟨convex_Ioc 0 s,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    nlinarith
  exact (strictConcaveOn_stationaryProfile a ha j k hjk s hs hj hk).add_concaveOn hlin

theorem fiberProfile_no_three_equal {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (j k : Fin n) (hjk : j ≠ k) (s L : ℝ) (hs : 0 < s)
    (hj : s ^ 2 ≤ (a j) ^ 2) (hk : s ^ 2 ≤ (a k) ^ 2)
    (r t : ℝ) (hr : 0 < r) (hrt : r < t) (hts : t < s)
    (he1 : fiberProfile a L r = fiberProfile a L t)
    (he2 : fiberProfile a L t = fiberProfile a L s) : False := by
  exact strictConcave_no_three_equal (strictConcaveOn_fiberProfile a ha j k hjk s L hs hj hk)
    r t s ⟨hr,(hrt.trans hts).le⟩ ⟨hs,le_rfl⟩ hrt hts he1 he2

theorem fiberProfile_larger_root_deriv_neg {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (j k : Fin n) (hjk : j ≠ k) (s L : ℝ) (hs : 0 < s)
    (hj : s ^ 2 ≤ (a j) ^ 2) (hk : s ^ 2 ≤ (a k) ^ 2)
    (r : ℝ) (hr : 0 < r) (hrs : r < s)
    (heq : fiberProfile a L r = fiberProfile a L s) :
    profileDerivative a s + L + sectionIntegral a / 2 < 0 := by
  have hf := strictConcaveOn_fiberProfile a ha j k hjk s L hs hj hk
  have hh := hf.lt_slope_of_hasDerivAt (show r ∈ Ioc 0 s from ⟨hr,hrs.le⟩)
    (show s ∈ Ioc 0 s from ⟨hs,le_rfl⟩) hrs (hasDerivAt_fiberProfile a ha L s hs)
  simpa [slope,heq] using hh

/-- The sign of the constant multiplier already follows from strict weight
ordering; no ambient differentiation of the original integral is needed. -/
theorem fiber_multiplier_negative_of_distinct_positive_values {n : ℕ}
    (a : Fin n → ℝ) (ha : Admissible a) (i j : Fin n)
    (hpos : 0 < a j) (hji : a j < a i) (L C : ℝ)
    (hi : (sectionGradient a i - L) * a i = C)
    (hj : (sectionGradient a j - L) * a j = C) : C < 0 := by
  have hg : sectionGradient a j < sectionGradient a i := by
    apply sectionGradient_strict_mono a ha j i
    nlinarith
  have hh : C * (a i - a j) = a i * a j * (sectionGradient a j - sectionGradient a i) := by
    nlinarith [hi,hj]
  have hneg : a i * a j * (sectionGradient a j - sectionGradient a i) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (hpos.trans hji) hpos) (sub_neg.mpr hg)
  have hgap : 0 < a i - a j := sub_pos.mpr hji
  nlinarith

#print axioms strictConcaveOn_fiberProfile
#print axioms fiber_multiplier_negative_of_distinct_positive_values

end SectionProof
