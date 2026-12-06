module

public import SectionProof.FiberTripleKernel

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

theorem tripleGainDensity_factor {n : ℕ} (a : Fin n → ℝ) (s r t : ℝ) (hrs : r < s) :
    tripleGainDensity a s r t = 2 / (s-r) *
      ((profileIntegrand0 a s t - profileIntegrand0 a r t) / (s-r) - profileIntegrand1 a s t) := by
  have hgap : s-r ≠ 0 := (sub_pos.mpr hrs).ne'
  unfold tripleGainDensity tripleDen profileIntegrand0 profileIntegrand1 profileFactor0 profileFactor1
  field_simp
  ring

theorem integrable_tripleGainDensity {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (s r : ℝ) (hr : 0 < r) (hrs : r < s) : Integrable (tripleGainDensity a s r) := by
  have hs := hr.trans hrs
  have hi := ((((integrable_profileIntegrand0 a ha s hs).sub
    (integrable_profileIntegrand0 a ha r hr)).mul_const ((s-r)⁻¹)).sub
    (integrable_profileIntegrand1 a ha s hs)).const_mul (2/(s-r))
  convert hi using 1
  ext t
  rw [tripleGainDensity_factor a s r t hrs]
  simp only [Pi.sub_apply]
  ring

theorem integrable_tripleErrorDensity {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) : Integrable (tripleErrorDensity a s r) := by
  have hc : Continuous (tripleErrorDensity a s r) := by
    unfold tripleErrorDensity
    apply Continuous.div₀
    · exact (continuous_id.pow 6).mul (continuous_sectionKernel a)
    · unfold tripleDen; fun_prop
    · intro t; unfold tripleDen; positivity
  apply ((integrable_pairCorrection a ha s hs).mul_const (1/r^2)).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  have hnonneg : 0 ≤ tripleErrorDensity a s r t := by
    unfold tripleErrorDensity tripleDen
    exact div_nonneg (mul_nonneg (by positivity) (sectionKernel_pos a t).le) (by positivity)
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg]
  have hp : 0 ≤ pairCorrection a s t := by
    unfold pairCorrection
    exact mul_nonneg (by positivity) (sectionKernel_pos a t).le
  calc
    tripleErrorDensity a s r t = pairCorrection a s t * (t^2/(1+r^2*t^2)) := by
      unfold tripleErrorDensity tripleDen pairCorrection
      field_simp
    _ ≤ pairCorrection a s t * (1/r^2) :=
      mul_le_mul_of_nonneg_left (profile_rational_bound r r t hr le_rfl) hp

theorem integral_tripleGainDensity_repr {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (s r : ℝ) (hr : 0 < r) (hrs : r < s) :
    (∫ t in Ioi (0 : ℝ), tripleGainDensity a s r t) =
      2/(s-r) * ((stationaryProfile a s - stationaryProfile a r)/(s-r) - profileDerivative a s) := by
  have hs := hr.trans hrs
  have h0s := (integrable_profileIntegrand0 a ha s hs).integrableOn (s := Ioi (0 : ℝ))
  have h0r := (integrable_profileIntegrand0 a ha r hr).integrableOn (s := Ioi (0 : ℝ))
  have h1 := (integrable_profileIntegrand1 a ha s hs).integrableOn (s := Ioi (0 : ℝ))
  have h01 : IntegrableOn (fun t => (profileIntegrand0 a s t - profileIntegrand0 a r t)/(s-r)) (Ioi 0) := by
    unfold IntegrableOn
    convert (h0s.sub h0r).div_const (s-r) using 1
  simp_rw [tripleGainDensity_factor a s r _ hrs]
  rw [integral_const_mul,integral_sub h01 h1,
    integral_div,integral_sub h0s h0r,
    stationaryProfile_integral_repr a s,stationaryProfile_integral_repr a r]
  unfold profileDerivative
  have hgap : s-r ≠ 0 := (sub_pos.mpr hrs).ne'
  field_simp
  ring

/-- Strict profile concavity supplies the positive coefficient of the
product increment. No multiplier or multivariable Hessian occurs here. -/
theorem integral_tripleGainDensity_pos {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i k : Fin n) (hik : i ≠ k) (s r : ℝ) (hr : 0 < r) (hrs : r < s)
    (hi : s^2 ≤ (a i)^2) (hk : s^2 ≤ (a k)^2) :
    0 < ∫ t in Ioi (0 : ℝ), tripleGainDensity a s r t := by
  have hs := hr.trans hrs
  have hf := strictConcaveOn_stationaryProfile a ha i k hik s hs hi hk
  have hh := hf.lt_slope_of_hasDerivAt (show r ∈ Ioc 0 s from ⟨hr,hrs.le⟩)
    (show s ∈ Ioc 0 s from ⟨hs,le_rfl⟩) hrs (hasDerivAt_stationaryProfile a ha s hs)
  have hsec : profileDerivative a s < (stationaryProfile a s - stationaryProfile a r)/(s-r) := by
    simpa [slope,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh
  rw [integral_tripleGainDensity_repr a ha s r hr hrs]
  exact mul_pos (div_pos (by norm_num) (sub_pos.mpr hrs)) (sub_pos.mpr hsec)

theorem sectionIntegral_triple_lower {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s r x y z h : ℝ) (hr : 0 < r) (hrs : r < s)
    (hi : a i = s) (hj : a j = r) (hl : a l = s)
    (hsum : x+y+z=2*s+r) (hsq : x^2+y^2+z^2=2*s^2+r^2)
    (hprod : x*y*z=s^2*r+h) (hb : Admissible (replaceThree a i j l x y z)) :
    sectionIntegral a + h*(∫ t in Ioi (0 : ℝ), tripleGainDensity a s r t) -
      h^2*(∫ t in Ioi (0 : ℝ), tripleErrorDensity a s r t) ≤
      sectionIntegral (replaceThree a i j l x y z) := by
  have h0 := (integrable_sectionKernel a ha).integrableOn (s := Ioi (0 : ℝ))
  have hG := (integrable_tripleGainDensity a ha s r hr hrs).integrableOn (s := Ioi (0 : ℝ))
  have hE := (integrable_tripleErrorDensity a ha s r (hr.trans hrs) hr).integrableOn (s := Ioi (0 : ℝ))
  have hB := (integrable_sectionKernel _ hb).integrableOn (s := Ioi (0 : ℝ))
  have h01 : IntegrableOn (fun t => sectionKernel a t + h*tripleGainDensity a s r t) (Ioi 0) := by
    convert h0.add (hG.const_mul h) using 1
  have hh := integral_mono (h01.sub (hE.const_mul (h^2))) hB
    (fun t => sectionKernel_triple_lower a i j l hij hil hjl s r x y z h t hi hj hl hsum hsq hprod)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub h01 (hE.const_mul (h^2)),
    integral_add h0 (hG.const_mul h),integral_const_mul,integral_const_mul] at hh
  exact hh

#print axioms integral_tripleGainDensity_pos
#print axioms sectionIntegral_triple_lower
end SectionProof
