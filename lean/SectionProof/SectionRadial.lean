module
public import SectionProof.SectionGeometry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
@[expose] public section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set Module
open scoped BigOperators Topology
namespace SectionProof

noncomputable def coordinateL1Equiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] PiLp 1 (fun _ : Fin n => ℝ) :=
  (WithLp.linearEquiv 2 ℝ _).trans (WithLp.linearEquiv 1 ℝ _).symm

noncomputable def sectionL1Subspace {n : ℕ} (a : Fin n → ℝ) :
    Submodule ℝ (PiLp 1 (fun _ : Fin n => ℝ)) :=
  (sectionSubspace a).map (coordinateL1Equiv n).toLinearMap

noncomputable def sectionL1Equiv {n : ℕ} (a : Fin n → ℝ) :
    sectionSubspace a ≃ₗ[ℝ] sectionL1Subspace a :=
  (coordinateL1Equiv n).submoduleMap (sectionSubspace a)

noncomputable def sectionL1Measure {n : ℕ} (a : Fin n → ℝ) :
    Measure (sectionL1Subspace a) :=
  (volume : Measure (sectionSubspace a)).map (sectionL1Equiv a)

instance sectionL1Measure_isAddHaar {n : ℕ} (a : Fin n → ℝ) :
    (sectionL1Measure a).IsAddHaarMeasure :=
  MapLinearEquiv.isAddHaarMeasure _ _

theorem sectionL1Equiv_norm {n : ℕ} (a : Fin n → ℝ) (x : sectionSubspace a) :
    ‖sectionL1Equiv a x‖ = crossGauge (x : EuclideanSpace ℝ (Fin n)) := by
  change ‖coordinateL1Equiv n (x : EuclideanSpace ℝ (Fin n))‖ = _
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem sectionL1_finrank {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : Admissible a) :
    Module.finrank ℝ (sectionL1Subspace a) = n-1 := by
  rw [← (sectionL1Equiv a).finrank_eq]
  exact finrank_sectionSubspace hn a ha

theorem sectionL1_unitBall_volume {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a) :
    (sectionL1Measure a).real (Metric.ball 0 1) = geometricSectionVolume a := by
  letI : Nontrivial (sectionL1Subspace a) :=
    nontrivial_of_finrank_pos (by rw [sectionL1_finrank hn a ha]; omega)
  rw [← addHaar_real_closedBall_eq_addHaar_real_ball]
  unfold sectionL1Measure Measure.real
  rw [Measure.map_apply (f := sectionL1Equiv a)
    (by exact (sectionL1Equiv a).toContinuousLinearEquiv.continuous.measurable)
    measurableSet_closedBall]
  change ((volume : Measure (sectionSubspace a)) _).toReal =
    ((volume : Measure (sectionSubspace a)) (geometricSectionRegion a)).toReal
  apply congrArg ENNReal.toReal
  apply congrArg (volume : Measure (sectionSubspace a))
  ext x
  simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,
    sectionL1Equiv_norm,geometricSectionRegion,mem_setOf_eq]

theorem integrable_pow_exp_neg (k : ℕ) :
    IntegrableOn (fun t : ℝ => t^k * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ)+1) (by positivity)
  convert h using 1
  funext t
  simp only [add_sub_cancel_right,Real.rpow_natCast]
  ring

theorem integral_pow_exp_neg (k : ℕ) :
    (∫ t : ℝ in Ioi 0, t^k * Real.exp (-t)) = (k.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial]
  rw [Real.Gamma_eq_integral (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [add_sub_cancel_right,Real.rpow_natCast]
  ring

theorem integrable_section_exponential {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a) :
    Integrable (fun x : sectionSubspace a =>
      Real.exp (-crossGauge (x : EuclideanSpace ℝ (Fin n)))) := by
  letI : Nontrivial (sectionL1Subspace a) :=
    nontrivial_of_finrank_pos (by rw [sectionL1_finrank hn a ha]; omega)
  have h : Integrable (fun y : sectionL1Subspace a => Real.exp (-‖y‖))
      (sectionL1Measure a) := by
    apply (integrable_fun_norm_addHaar (sectionL1Measure a)
      (f := fun r => Real.exp (-r))).mpr
    simpa only [smul_eq_mul] using integrable_pow_exp_neg
      (Module.finrank ℝ (sectionL1Subspace a)-1)
  have h' := (integrable_map_equiv
    (sectionL1Equiv a).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    (fun y => Real.exp (-‖y‖))).mp h
  change Integrable (fun x => Real.exp (-‖sectionL1Equiv a x‖)) volume at h'
  simpa only [sectionL1Equiv_norm] using h'

/-- Radial integration on the actual Euclidean hyperplane. The auxiliary
L1 norm uses the transported Euclidean measure, not its default Haar normalization. -/
theorem sectionExponentialIntegral_eq_factorial_volume {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    sectionExponentialIntegral a = ((n-1).factorial : ℝ) * geometricSectionVolume a := by
  letI : Nontrivial (sectionL1Subspace a) :=
    nontrivial_of_finrank_pos (by rw [sectionL1_finrank hn a ha]; omega)
  have hmap := integral_map_equiv (μ := (volume : Measure (sectionSubspace a)))
    (sectionL1Equiv a).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    (fun y => Real.exp (-‖y‖))
  change (∫ y : sectionL1Subspace a, Real.exp (-‖y‖) ∂sectionL1Measure a) =
    ∫ x : sectionSubspace a, Real.exp (-‖sectionL1Equiv a x‖) at hmap
  simp only [sectionL1Equiv_norm] at hmap
  rw [sectionExponentialIntegral,← hmap,
    integral_fun_norm_addHaar (sectionL1Measure a) (fun r => Real.exp (-r)),
    sectionL1_finrank hn a ha,sectionL1_unitBall_volume hn a ha]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rw [integral_pow_exp_neg]
  have hn' : n-1 = (n-1-1)+1 := by omega
  conv_rhs => rw [hn',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hnR : ((n-1 : ℕ) : ℝ) = ((n-1-1 : ℕ) : ℝ)+1 := by exact_mod_cast hn'
  rw [hnR]
  ring

#print axioms sectionExponentialIntegral_eq_factorial_volume
#print axioms integrable_section_exponential
end SectionProof
