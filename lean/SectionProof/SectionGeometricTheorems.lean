module
public import SectionProof.SectionGeometryClosure
public import SectionProof.FiberClosure
@[expose] public section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators
namespace SectionProof

noncomputable def geometricVolumeFactor (n : ℕ) : ℝ :=
  (2:ℝ)^n / (Real.pi * (n-1).factorial)

noncomputable def geometricMaximumValue (n : ℕ) : ℝ :=
  geometricVolumeFactor n * maxSectionValue n

noncomputable def normalizedGeometricSectionVolume {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  geometricSectionVolume a / geometricVolumeFactor n

theorem geometricVolumeFactor_pos (n : ℕ) : 0 < geometricVolumeFactor n := by
  unfold geometricVolumeFactor
  positivity

theorem faceCentroid_mem_section_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    faceCentroid n ∈ sectionSubspace a ↔ (∑ i, a i)=0 := by
  rw [mem_sectionSubspace]
  simp only [faceCentroid,PiLp.toLp_apply,← Finset.sum_mul]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [mul_eq_zero,hnR]

theorem admissible_iff_geometric_normal {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    Admissible a ↔ ‖normalVector a‖=1 ∧ faceCentroid n ∈ sectionSubspace a := by
  constructor
  · intro ha
    exact ⟨normalVector_norm a ha,faceCentroid_mem_section a ha⟩
  · rintro ⟨hunit,hcentroid⟩
    refine ⟨(faceCentroid_mem_section_iff hn a).mp hcentroid,?_⟩
    have h := EuclideanSpace.real_norm_sq_eq (normalVector a)
    rw [hunit] at h
    change (1:ℝ)^2 = ∑ i, (a i)^2 at h
    simpa only [one_pow] using h.symm

theorem normalizedGeometricSectionVolume_eq_integral {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    normalizedGeometricSectionVolume a = sectionIntegral a := by
  unfold normalizedGeometricSectionVolume
  rw [geometricSectionVolume_eq_sectionIntegral hn a ha]
  change geometricVolumeFactor n * sectionIntegral a / geometricVolumeFactor n = _
  exact mul_div_cancel_left₀ _ (geometricVolumeFactor_pos n).ne'

theorem geometric_section_maximum (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a) : geometricSectionVolume a ≤ geometricMaximumValue n := by
  rw [geometricSectionVolume_eq_sectionIntegral hn a ha]
  exact mul_le_mul_of_nonneg_left (sectionMaximumConjecture_proved n hn a ha)
    (geometricVolumeFactor_pos n).le

theorem geometric_maximum_attained (n : ℕ) (hn : 2 ≤ n) :
    Admissible (if n<6 then twoCoordinate n else oneLarge n) ∧
    geometricSectionVolume (if n<6 then twoCoordinate n else oneLarge n) =
      geometricMaximumValue n := by
  have ha := (sectionMaximum_attained n hn).1
  exact ⟨ha,geometricSectionVolume_eq_sectionIntegral hn _ ha⟩

theorem geometric_equality_iff_orbit (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : Admissible a) :
    geometricSectionVolume a = geometricMaximumValue n ↔ ExtremalOrbit a := by
  rw [geometricSectionVolume_eq_sectionIntegral hn a ha]
  change geometricVolumeFactor n * sectionIntegral a =
    geometricVolumeFactor n * maxSectionValue n ↔ _
  rw [mul_right_inj' (geometricVolumeFactor_pos n).ne']
  exact integral_eq_max_iff_orbit n hn a ha

theorem geometric_uniform_quadratic_stability (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ v : Fin n → ℝ, ExtremalOrbit v ∧
      geometricVolumeFactor n * (Real.exp (-1)/519200 * squaredDistance a v) ≤
        geometricMaximumValue n - geometricSectionVolume a := by
  obtain ⟨v,hv,hbound⟩ := uniform_orbit_quadratic_stability n hn a ha
  refine ⟨v,hv,?_⟩
  rw [geometricSectionVolume_eq_sectionIntegral (by omega) a ha]
  exact (mul_le_mul_of_nonneg_left hbound (geometricVolumeFactor_pos n).le).trans_eq (by
    unfold geometricMaximumValue geometricVolumeFactor
    ring)

theorem normalized_geometric_uniform_stability (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ v : Fin n → ℝ, ExtremalOrbit v ∧
      Real.exp (-1)/519200 * squaredDistance a v ≤
        maxSectionValue n - normalizedGeometricSectionVolume a := by
  rw [normalizedGeometricSectionVolume_eq_integral (by omega) a ha]
  exact uniform_orbit_quadratic_stability n hn a ha

#print axioms geometric_section_maximum
#print axioms geometric_equality_iff_orbit
#print axioms geometric_uniform_quadratic_stability
end SectionProof
