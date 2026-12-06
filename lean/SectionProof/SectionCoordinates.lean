module
public import SectionProof.SectionLaplace
public import Mathlib.Analysis.Normed.Module.Span
@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology RealInnerProductSpace
namespace SectionProof

noncomputable def sectionDecompositionIsometry {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    WithLp 2 (ℝ × sectionSubspace a) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((LinearIsometryEquiv.toSpanUnitSingleton (normalVector a) (normalVector_norm a ha)).withLpProdCongr
    2 (LinearIsometryEquiv.refl ℝ (sectionSubspace a))).trans
    (ℝ ∙ normalVector a).orthogonalDecomposition.symm

noncomputable def sectionCoordinatesEquiv {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    (ℝ × sectionSubspace a) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (sectionSubspace a)).symm.trans
    (sectionDecompositionIsometry a ha).toContinuousLinearEquiv

theorem sectionCoordinatesEquiv_apply {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (z : ℝ × sectionSubspace a) :
    sectionCoordinatesEquiv a ha z = z.1 • normalVector a +
      (z.2 : EuclideanSpace ℝ (Fin n)) := by
  rfl

theorem measurePreserving_sectionCoordinates {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    MeasurePreserving (sectionCoordinatesEquiv a ha) volume volume := by
  exact (sectionDecompositionIsometry a ha).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (sectionSubspace a))

theorem integral_sectionCoordinates {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin n) → F) :
    (∫ z : ℝ × sectionSubspace a, f (sectionCoordinatesEquiv a ha z)) = ∫ y, f y := by
  exact (measurePreserving_sectionCoordinates a ha).integral_comp
    (sectionCoordinatesEquiv a ha).toHomeomorph.measurableEmbedding f

theorem inner_normal_sectionCoordinates {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (z : ℝ × sectionSubspace a) :
    ⟪normalVector a, sectionCoordinatesEquiv a ha z⟫ = z.1 := by
  have hz := (Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2.property)
  rw [sectionCoordinatesEquiv_apply,inner_add_right,inner_smul_right,hz,
    real_inner_self_eq_norm_sq,normalVector_norm a ha]
  simp

theorem crossGauge_add_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    crossGauge (x+y) ≤ crossGauge x+crossGauge y := by
  unfold crossGauge
  simp only [PiLp.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)

theorem crossGauge_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    crossGauge (-x) = crossGauge x := by simp [crossGauge]

theorem crossExponential_translate_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    crossExponential (x+y) ≤ Real.exp (crossGauge y)*crossExponential x := by
  have hh := crossGauge_add_le (x+y) (-y)
  simp only [add_neg_cancel_right,crossGauge_neg] at hh
  rw [crossExponential,crossExponential,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hh])

theorem integrable_section_translate {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a) (t : ℝ) :
    Integrable (fun x : sectionSubspace a =>
      crossExponential (t • normalVector a + (x : EuclideanSpace ℝ (Fin n)))) := by
  apply ((integrable_section_exponential hn a ha).const_mul
    (Real.exp (crossGauge (t • normalVector a)))).mono'
  · apply Continuous.aestronglyMeasurable
    exact Real.continuous_exp.comp
      (((continuous_crossGauge n).comp (continuous_const.add continuous_subtypeVal)).neg)
  · exact Filter.Eventually.of_forall (fun x => by
      change |Real.exp (-crossGauge _)| ≤ _
      rw [abs_of_pos (Real.exp_pos _),add_comm]
      exact crossExponential_translate_le _ _)

noncomputable def sectionMarginal {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ x : sectionSubspace a, crossExponential
    (t • normalVector a + (x : EuclideanSpace ℝ (Fin n)))

theorem sectionMarginal_zero {n : ℕ} (a : Fin n → ℝ) :
    sectionMarginal a 0 = sectionExponentialIntegral a := by
  simp [sectionMarginal,sectionExponentialIntegral,crossExponential]

theorem integrable_sectionMarginal {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    Integrable (sectionMarginal a) := by
  have h := ((measurePreserving_sectionCoordinates a ha).integrable_comp_emb
    (sectionCoordinatesEquiv a ha).toHomeomorph.measurableEmbedding
    (g := crossExponential)).mpr (integrable_crossExponential n)
  have hh := h.integral_prod_left
  change Integrable (fun t : ℝ => ∫ x : sectionSubspace a,
    crossExponential (t • normalVector a + (x : EuclideanSpace ℝ (Fin n)))) volume
  simpa only [Function.comp_apply,sectionCoordinatesEquiv_apply] using hh

theorem continuousAt_sectionMarginal_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a) : ContinuousAt (sectionMarginal a) 0 := by
  apply continuousAt_of_dominated (bound := fun x : sectionSubspace a =>
    Real.exp (crossGauge (normalVector a)) * crossExponential (x : EuclideanSpace ℝ (Fin n)))
  · exact Filter.Eventually.of_forall (fun t => (integrable_section_translate hn a ha t).aestronglyMeasurable)
  · have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [ht] with t ht
    exact Filter.Eventually.of_forall (fun x => by
      change ‖Real.exp (-crossGauge _)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      change crossExponential _ ≤ _
      rw [add_comm]
      apply (crossExponential_translate_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      rw [crossGauge_smul]
      exact mul_le_of_le_one_left (crossGauge_nonneg _) ht.le)
  · exact (integrable_section_exponential hn a ha).const_mul _
  · exact Filter.Eventually.of_forall (fun x => by
      apply Continuous.continuousAt
      exact Real.continuous_exp.comp (((continuous_crossGauge n).comp
        ((continuous_id.smul continuous_const).add continuous_const)).neg))

#print axioms measurePreserving_sectionCoordinates
#print axioms integrable_sectionMarginal
end SectionProof
