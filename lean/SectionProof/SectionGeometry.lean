module

public import SectionProof.Problem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SectionProof

noncomputable def crossGauge {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, |x i|
noncomputable def normalVector {n : ℕ} (a : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
noncomputable def sectionSubspace {n : ℕ} (a : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ normalVector a)ᗮ
noncomputable def faceCentroid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ => 1/(n : ℝ))
def geometricSectionRegion {n : ℕ} (a : Fin n → ℝ) : Set (sectionSubspace a) :=
  {x | crossGauge (x : EuclideanSpace ℝ (Fin n)) ≤ 1}
/-- Intrinsic Euclidean Lebesgue volume on the actual hyperplane. This
definition does not use sectionIntegral or the claimed volume formula. -/
noncomputable def geometricSectionVolume {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (volume : Measure (sectionSubspace a)).real (geometricSectionRegion a)
noncomputable def sectionExponentialIntegral {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ x : sectionSubspace a, Real.exp (-crossGauge (x : EuclideanSpace ℝ (Fin n)))

theorem crossGauge_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ crossGauge x :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem continuous_crossGauge (n : ℕ) : Continuous (@crossGauge n) := by
  unfold crossGauge
  exact continuous_finsetSum _ (fun i _ => (PiLp.continuous_apply 2 _ i).abs)

theorem crossGauge_smul {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    crossGauge (r • x) = |r| * crossGauge x := by
  unfold crossGauge
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

theorem norm_le_crossGauge {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ crossGauge x := by
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at hs
  rw [← EuclideanSpace.real_norm_sq_eq] at hs
  have hg := crossGauge_nonneg x
  change ‖x‖^2 ≤ (crossGauge x)^2 at hs
  nlinarith only [hs,hg,norm_nonneg x]

theorem crossGauge_le_dimension_mul_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    crossGauge x ≤ (n : ℝ)*‖x‖ := by
  have hh : (∑ i : Fin n, |x i|) ≤ ∑ _i : Fin n, ‖x‖ :=
    Finset.sum_le_sum (fun i _ => by simpa using PiLp.norm_apply_le x i)
  simpa [crossGauge] using hh

theorem normalVector_norm {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) : ‖normalVector a‖=1 := by
  have hh := EuclideanSpace.real_norm_sq_eq (normalVector a)
  change ‖normalVector a‖^2=∑ i, (a i)^2 at hh
  rw [ha.2] at hh
  nlinarith only [hh,norm_nonneg (normalVector a)]

theorem mem_sectionSubspace {n : ℕ} (a : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ sectionSubspace a ↔ (∑ i, a i*x i)=0 := by
  rw [sectionSubspace,Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [normalVector,PiLp.inner_apply,mul_comm]

theorem faceCentroid_mem_section {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) :
    faceCentroid n ∈ sectionSubspace a := by
  rw [mem_sectionSubspace]
  simp only [faceCentroid,PiLp.toLp_apply,← Finset.sum_mul,ha.1,zero_mul]

theorem finrank_sectionSubspace {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : Admissible a) :
    Module.finrank ℝ (sectionSubspace a)=n-1 := by
  have hv : normalVector a ≠ 0 := by intro h; simpa [h] using normalVector_norm a ha
  have hh := (ℝ ∙ normalVector a).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at hh
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hh
  change 1+Module.finrank ℝ (sectionSubspace a)=n at hh
  omega

theorem isClosed_geometricSectionRegion {n : ℕ} (a : Fin n → ℝ) :
    IsClosed (geometricSectionRegion a) :=
  isClosed_le ((continuous_crossGauge n).comp continuous_subtypeVal) continuous_const

theorem isCompact_geometricSectionRegion {n : ℕ} (a : Fin n → ℝ) :
    IsCompact (geometricSectionRegion a) := by
  apply (isCompact_closedBall (0 : sectionSubspace a) 1).of_isClosed_subset
    (isClosed_geometricSectionRegion a)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_crossGauge (x : EuclideanSpace ℝ (Fin n))).trans hx

theorem geometricSectionRegion_volume_lt_top {n : ℕ} (a : Fin n → ℝ) :
    (volume : Measure (sectionSubspace a)) (geometricSectionRegion a) < ⊤ :=
  (isCompact_geometricSectionRegion a).measure_lt_top

/-- A precise statement of the remaining bridge, not an axiom or a proved
identity in this module. -/
def GeometricVolumeFormula : Prop := ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℝ, Admissible a →
  geometricSectionVolume a = (2 : ℝ)^n / (Real.pi * (n-1).factorial) * sectionIntegral a

#print axioms finrank_sectionSubspace
#print axioms geometricSectionRegion_volume_lt_top
end SectionProof
