module
public import SectionProof.SectionFourier
@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace FourierTransform
namespace SectionProof

theorem integral_sectionKernel_full {n : ℕ} (a : Fin n → ℝ) :
    (∫ t : ℝ, sectionKernel a t) = 2*sectionIntegral a := by
  have he : ∀ t : ℝ, sectionKernel a |t| = sectionKernel a t := by
    intro t
    simp only [sectionKernel,sq_abs]
  simpa only [sectionKernel,sq_abs,sectionIntegral] using
    (integral_comp_abs (f := sectionKernel a))

theorem integrable_complexSectionMarginal {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    Integrable (complexSectionMarginal a) := (integrable_sectionMarginal a ha).ofReal

theorem integrable_fourier_complexSectionMarginal {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) : Integrable (𝓕 (complexSectionMarginal a)) := by
  have hh := ((integrable_sectionKernel a ha).comp_mul_left'
    (show 2*Real.pi ≠ 0 by positivity)).ofReal (𝕜 := ℂ)
  have h := hh.const_mul ((2:ℂ)^n)
  convert h using 1
  funext w
  exact fourier_complexSectionMarginal a ha w

theorem integral_fourier_complexSectionMarginal {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) :
    (∫ w : ℝ, 𝓕 (complexSectionMarginal a) w) =
      ((2:ℂ)^n / (Real.pi : ℂ)) * (sectionIntegral a : ℂ) := by
  simp_rw [fourier_complexSectionMarginal a ha]
  rw [integral_const_mul,integral_complex_ofReal,Measure.integral_comp_mul_left,
    integral_sectionKernel_full]
  simp only [smul_eq_mul,abs_inv,abs_of_pos (show (0:ℝ)<2*Real.pi by positivity)]
  push_cast
  ring

/-- Fourier inversion at the origin, with all integrability and continuity
hypotheses proved for the actual hyperplane marginal. -/
theorem sectionExponentialIntegral_eq_sectionIntegral {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    sectionExponentialIntegral a = (2:ℝ)^n / Real.pi * sectionIntegral a := by
  have hc : ContinuousAt (complexSectionMarginal a) 0 :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_sectionMarginal_zero hn a ha)
  have hi := (integrable_complexSectionMarginal a ha).fourierInv_fourier_eq
    (integrable_fourier_complexSectionMarginal a ha) hc
  rw [Real.fourierInv_eq'] at hi
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_smul] at hi
  rw [integral_fourier_complexSectionMarginal a ha] at hi
  change (2:ℂ)^n / (Real.pi:ℂ) * (sectionIntegral a:ℂ) =
    (sectionMarginal a 0 : ℂ) at hi
  rw [sectionMarginal_zero] at hi
  have hh : (2:ℝ)^n / Real.pi * sectionIntegral a = sectionExponentialIntegral a := by
    exact_mod_cast hi
  exact hh.symm

/-- The true geometric section volume, with intrinsic Euclidean Lebesgue
measure and the exact dimensional constant. -/
theorem geometricSectionVolume_eq_sectionIntegral {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    geometricSectionVolume a = (2:ℝ)^n / (Real.pi * (n-1).factorial) * sectionIntegral a := by
  have hr := sectionExponentialIntegral_eq_factorial_volume hn a ha
  have hf := sectionExponentialIntegral_eq_sectionIntegral hn a ha
  have hfac : ((n-1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n-1))
  rw [hr] at hf
  apply (mul_left_cancel₀ hfac)
  rw [hf]
  field_simp
  <;> ring

theorem geometricVolumeFormula_proved : GeometricVolumeFormula := by
  intro n hn a ha
  exact geometricSectionVolume_eq_sectionIntegral hn a ha

#print axioms geometricVolumeFormula_proved
#print axioms sectionExponentialIntegral_eq_sectionIntegral
end SectionProof
