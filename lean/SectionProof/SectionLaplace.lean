module
public import SectionProof.SectionRadial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Fourier.Inversion
@[expose] public section
set_option autoImplicit false
open MeasureTheory Set intervalIntegral
open scoped BigOperators Topology
namespace SectionProof

noncomputable def laplaceWave (w x : ℝ) : ℂ :=
  Complex.exp (-((|x| : ℝ) : ℂ) - (w : ℂ)*x*Complex.I)

theorem laplaceWave_nonpos (w x : ℝ) (hx : x ≤ 0) :
    laplaceWave w x = Complex.exp ((1-(w : ℂ)*Complex.I)*x) := by
  unfold laplaceWave
  rw [abs_of_nonpos hx,Complex.ofReal_neg]
  congr 1
  ring

theorem laplaceWave_nonneg (w x : ℝ) (hx : 0 ≤ x) :
    laplaceWave w x = Complex.exp ((-1-(w : ℂ)*Complex.I)*x) := by
  unfold laplaceWave
  rw [abs_of_nonneg hx]
  congr 1
  ring

theorem integrableOn_laplaceWave_Iic (w : ℝ) : IntegrableOn (laplaceWave w) (Iic 0) := by
  apply (integrableOn_congr_fun (fun x hx => laplaceWave_nonpos w x hx)
    measurableSet_Iic).mpr
  apply integrableOn_exp_mul_complex_Iic
  simp

theorem integrableOn_laplaceWave_Ioi (w : ℝ) : IntegrableOn (laplaceWave w) (Ioi 0) := by
  apply (integrableOn_congr_fun (fun x (hx : x ∈ Ioi (0:ℝ)) => laplaceWave_nonneg w x hx.le)
    measurableSet_Ioi).mpr
  apply integrableOn_exp_mul_complex_Ioi
  simp

theorem integrable_laplaceWave (w : ℝ) : Integrable (laplaceWave w) := by
  have h := (integrableOn_laplaceWave_Iic w).union (integrableOn_laplaceWave_Ioi w)
  simpa only [Iic_union_Ioi,integrableOn_univ] using h

theorem norm_laplaceWave (w x : ℝ) : ‖laplaceWave w x‖ = Real.exp (-|x|) := by
  simp [laplaceWave,Complex.norm_exp]

theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  simpa only [norm_laplaceWave] using (integrable_laplaceWave 0).norm

theorem integral_laplaceWave (w : ℝ) :
    (∫ x : ℝ, laplaceWave w x) = (2 : ℂ)/(1+(w : ℂ)^2) := by
  rw [← integral_Iic_add_Ioi (integrableOn_laplaceWave_Iic w)
    (integrableOn_laplaceWave_Ioi w)]
  have hL : (∫ x : ℝ in Iic 0, laplaceWave w x) = 1/(1-(w : ℂ)*Complex.I) := by
    calc
      _ = ∫ x : ℝ in Iic 0, Complex.exp ((1-(w : ℂ)*Complex.I)*x) :=
        setIntegral_congr_fun measurableSet_Iic (fun x hx => laplaceWave_nonpos w x hx)
      _ = _ := by rw [integral_exp_mul_complex_Iic (by simp)]; simp
  have hR : (∫ x : ℝ in Ioi 0, laplaceWave w x) = 1/(1+(w : ℂ)*Complex.I) := by
    calc
      _ = ∫ x : ℝ in Ioi 0, Complex.exp ((-1-(w : ℂ)*Complex.I)*x) :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => laplaceWave_nonneg w x hx.le)
      _ = _ := by
        rw [integral_exp_mul_complex_Ioi (by simp)]
        rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,
          show (-1-(w:ℂ)*Complex.I) = -(1+(w:ℂ)*Complex.I) by ring]
        rw [neg_div_neg_eq]
  rw [hL,hR]
  have h1 : 1-(w : ℂ)*Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have h2 : 1+(w : ℂ)*Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have h3 : 1+(w : ℂ)^2 ≠ 0 := by
    exact_mod_cast (ne_of_gt (show (0 : ℝ) < 1+w^2 by positivity))
  field_simp
  linear_combination (2*(w:ℂ)^2) * Complex.I_sq

noncomputable def crossExponential {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-crossGauge x)

theorem crossExponential_eq_prod {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    crossExponential x = ∏ i, Real.exp (-|x i|) := by
  rw [crossExponential,crossGauge,← Finset.sum_neg_distrib,Real.exp_sum]

theorem integrable_crossExponential (n : ℕ) : Integrable (@crossExponential n) := by
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-|x i|)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_abs)
  have hh := (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (g := fun x : Fin n → ℝ => ∏ i, Real.exp (-|x i|))
  rw [← hh] at hp
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
    ∏ i, Real.exp (-|x i|)) volume at hp
  simpa only [← crossExponential_eq_prod] using hp

#print axioms integral_laplaceWave
#print axioms integrable_crossExponential
end SectionProof
