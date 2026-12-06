module
public import SectionProof.SectionCoordinates
public import SectionProof.SectionIntegrability
@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace FourierTransform
namespace SectionProof

noncomputable def ambientLaplaceWave {n : ℕ} (a : Fin n → ℝ) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℂ := ∏ i, laplaceWave (w*a i) (y i)

theorem integrable_ambientLaplaceWave {n : ℕ} (a : Fin n → ℝ) (w : ℝ) :
    Integrable (ambientLaplaceWave a w) := by
  have hp : Integrable (fun y : Fin n → ℝ => ∏ i, laplaceWave (w*a i) (y i)) :=
    Integrable.fintype_prod (fun i => integrable_laplaceWave (w*a i))
  have hh := (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (g := fun y : Fin n → ℝ => ∏ i, laplaceWave (w*a i) (y i))
  rw [← hh] at hp
  change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
    ∏ i, laplaceWave (w*a i) (y i)) volume at hp
  exact hp

theorem integral_ambientLaplaceWave {n : ℕ} (a : Fin n → ℝ) (w : ℝ) :
    (∫ y, ambientLaplaceWave a w y) = (2:ℂ)^n * (sectionKernel a w : ℂ) := by
  have h := (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (fun y : Fin n → ℝ => ∏ i, laplaceWave (w*a i) (y i))
  change (∫ y, ambientLaplaceWave a w y) = _ at h
  rw [h,integral_fintype_prod_volume_eq_prod]
  simp only [integral_laplaceWave,div_eq_mul_inv,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  simp only [sectionKernel,Complex.ofReal_prod,Complex.ofReal_inv,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

theorem inner_normal_eq_sum {n : ℕ} (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪normalVector a,y⟫ = ∑ i, a i*y i := by
  simp [normalVector,PiLp.inner_apply,mul_comm]

theorem ambientLaplaceWave_eq {n : ℕ} (a : Fin n → ℝ) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ambientLaplaceWave a w y =
      Complex.exp (-((w*⟪normalVector a,y⟫ : ℝ) : ℂ)*Complex.I) *
      (crossExponential y : ℂ) := by
  unfold ambientLaplaceWave laplaceWave
  rw [← Complex.exp_sum,crossExponential,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  rw [inner_normal_eq_sum,crossGauge]
  push_cast
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  rw [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum,Finset.sum_mul]
  ring

noncomputable def complexSectionMarginal {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℂ :=
  (sectionMarginal a t : ℂ)

theorem complexSectionMarginal_eq_integral {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    complexSectionMarginal a t = ∫ x : sectionSubspace a,
      (crossExponential (t • normalVector a + (x : EuclideanSpace ℝ (Fin n))) : ℂ) := by
  unfold complexSectionMarginal sectionMarginal
  exact (integral_ofReal (𝕜 := ℂ)).symm

theorem integral_section_wave {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) (w t : ℝ) :
    (∫ x : sectionSubspace a, ambientLaplaceWave a w (sectionCoordinatesEquiv a ha (t,x))) =
      Complex.exp (-((w*t : ℝ) : ℂ)*Complex.I) * complexSectionMarginal a t := by
  simp only [ambientLaplaceWave_eq]
  simp only [inner_normal_sectionCoordinates]
  simp only [sectionCoordinatesEquiv_apply,integral_const_mul]
  rw [complexSectionMarginal_eq_integral]

theorem fourier_complexSectionMarginal {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) (w : ℝ) :
    𝓕 (complexSectionMarginal a) w =
      (2:ℂ)^n * (sectionKernel a (2*Real.pi*w) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hi := ((measurePreserving_sectionCoordinates a ha).integrable_comp_emb
    (sectionCoordinatesEquiv a ha).toHomeomorph.measurableEmbedding
    (g := ambientLaplaceWave a (2*Real.pi*w))).mpr (integrable_ambientLaplaceWave a _)
  calc
    _ = ∫ t : ℝ, ∫ x : sectionSubspace a,
        ambientLaplaceWave a (2*Real.pi*w) (sectionCoordinatesEquiv a ha (t,x)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        rw [integral_section_wave]
        congr 2
        push_cast
        ring)
    _ = ∫ z : ℝ × sectionSubspace a,
        ambientLaplaceWave a (2*Real.pi*w) (sectionCoordinatesEquiv a ha z) :=
      (integral_prod _ hi).symm
    _ = ∫ y, ambientLaplaceWave a (2*Real.pi*w) y := integral_sectionCoordinates a ha _
    _ = _ := integral_ambientLaplaceWave a _

#print axioms fourier_complexSectionMarginal
end SectionProof
