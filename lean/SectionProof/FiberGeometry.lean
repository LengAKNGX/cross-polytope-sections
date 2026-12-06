module

public import SectionProof.LargeUniformStability

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem squaredDistance_eq_two_sub_inner {n : ℕ} (a b : Fin n → ℝ)
    (ha : Admissible a) (hb : Admissible b) :
    squaredDistance a b = 2 - 2 * coefficientInner a b := by
  have hh := squaredNorm_sub_scaled a b ha hb 1
  have heq : squaredNorm (fun i => a i - 1 * b i) = squaredDistance a b := by
    simp [squaredNorm,squaredDistance]
  rw [heq] at hh
  linarith

theorem coefficientInner_two_level {n : ℕ} (a v : Fin n → ℝ) (k : Fin n) (r : ℝ)
    (hrest : ∀ i, i ≠ k → v i = r) :
    coefficientInner a v = r * (∑ i, a i) + (v k - r) * a k := by
  classical
  have hid (i : Fin n) : a i * v i = r * a i + if i = k then (v k - r) * a k else 0 := by
    by_cases hik : i = k
    · subst i; simp; ring
    · rw [hrest i hik]
      simp [hik]
      ring
  unfold coefficientInner
  simp_rw [hid,Finset.sum_add_distrib,← Finset.mul_sum]
  simp

/-- On the zero-sum unit sphere the distance to a two-level target depends only
on the exceptional coordinate. No positivity assumption is needed. -/
theorem same_exceptional_coordinate_same_distance {n : ℕ} (a c v : Fin n → ℝ)
    (ha : Admissible a) (hc : Admissible c) (hv : Admissible v)
    (k : Fin n) (r : ℝ) (hrest : ∀ i, i ≠ k → v i = r) (hcoord : a k = c k) :
    squaredDistance a v = squaredDistance c v := by
  rw [squaredDistance_eq_two_sub_inner a v ha hv,squaredDistance_eq_two_sub_inner c v hc hv,
    coefficientInner_two_level a v k r hrest,coefficientInner_two_level c v k r hrest,
    ha.1,hc.1,hcoord]

noncomputable def scalarOverlap (m : ℕ) (tau : ℝ) : ℝ :=
  (((m : ℝ) + 2) * (tau + (m : ℝ))) /
    (Real.sqrt (((m : ℝ) + 2) * ((m : ℝ) + 1)) * Real.sqrt (scalarDenominator m tau))

noncomputable def scalarGeometricDistance (m : ℕ) (tau : ℝ) : ℝ := 2 - 2 * scalarOverlap m tau

theorem scalarOverlap_sq (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) :
    (scalarOverlap m tau) ^ 2 = 1 - ((m : ℝ) / ((m : ℝ) + 1)) * scalarShapeError m tau := by
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hR : 0 < ((m : ℝ) + 2) * ((m : ℝ) + 1) := by positivity
  have hD := scalarDenominator_pos m hm tau
  unfold scalarOverlap scalarShapeError
  simp only [div_pow,mul_pow,Real.sq_sqrt hR.le,Real.sq_sqrt hD.le]
  unfold scalarDenominator
  field_simp
  ring

theorem scalarGeometricDistance_le_shape (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarGeometricDistance m tau ≤ 2 * scalarShapeError m tau := by
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hH := scalarShapeError_nonneg m hm tau
  have hs := scalarOverlap_sq m hm tau
  have hO : 0 ≤ scalarOverlap m tau := by unfold scalarOverlap; positivity
  have hr0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
  have hr1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hprod0 := mul_nonneg hr0 hH
  have hprod1 := mul_le_of_le_one_left hH hr1
  have hOU : scalarOverlap m tau ≤ 1 := by nlinarith
  have hsqO : (scalarOverlap m tau) ^ 2 ≤ scalarOverlap m tau := by
    nlinarith [mul_nonneg hO (sub_nonneg.mpr hOU)]
  unfold scalarGeometricDistance
  nlinarith

theorem singleParameter_distance_geometric (m : ℕ) (hm : 1 ≤ m)
    (j k : Fin (m + 2)) (hjk : j ≠ k) (tau : ℝ) (htau : 1 ≤ tau) :
    squaredDistance (singleParameterVector (m + 2) j k tau)
      (singleParameterVector (m + 2) j k 1) = scalarGeometricDistance m tau := by
  let a := singleParameterVector (m + 2) j k tau
  let v := singleParameterVector (m + 2) j k 1
  have ha : Admissible a := singleParameterVector_admissible (m + 2) (by omega) j k hjk tau htau
  have hv : Admissible v := singleParameterVector_admissible (m + 2) (by omega) j k hjk 1 (by norm_num)
  have hDt : normalDenominator (m + 2) tau = scalarDenominator m tau := by
    unfold normalDenominator scalarDenominator
    push_cast
    ring
  have hD1 : normalDenominator (m + 2) 1 = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
    unfold normalDenominator
    push_cast
    ring
  let r := (Real.sqrt (((m : ℝ) + 2) * ((m : ℝ) + 1)))⁻¹
  have hrest : ∀ i, i ≠ k → v i = r := by
    intro i hik
    simp [v,singleParameterVector,hik,hD1,r]
  have hak : a k = -(tau + (m : ℝ)) / Real.sqrt (scalarDenominator m tau) := by
    dsimp [a]
    simp [singleParameterVector,hDt]
  have hvk : v k = -((m : ℝ) + 1) / Real.sqrt (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
    dsimp [v]
    simp [singleParameterVector,hD1]
    congr 1
    push_cast
    ring
  rw [squaredDistance_eq_two_sub_inner a v ha hv,coefficientInner_two_level a v k r hrest,ha.1,hak,hvk]
  dsimp [r,scalarGeometricDistance,scalarOverlap]
  field_simp
  ring

/-- An actual Euclidean quadratic deficit bound on the entire one-parameter
family, with one absolute constant for all dimensions n>=6. -/
theorem singleParameter_uniform_quadratic_stability (m : ℕ) (hm : 4 ≤ m)
    (j k : Fin (m + 2)) (hjk : j ≠ k) (tau : ℝ) (htau : 1 ≤ tau) :
    Real.exp (-1) / 256000 *
      squaredDistance (singleParameterVector (m + 2) j k tau)
        (singleParameterVector (m + 2) j k 1) ≤
      scalarSectionIntegral m 1 - scalarSectionIntegral m tau := by
  have hscalar := scalar_all_uniform_shape_gap m hm tau htau
  have hgeom := scalarGeometricDistance_le_shape m (by omega) tau htau
  rw [singleParameter_distance_geometric m (by omega) j k hjk tau htau]
  have hh := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ Real.exp (-1) / 256000 by positivity)
  linarith

theorem fiber_uniform_stability_of_domination (m : ℕ) (hm : 4 ≤ m)
    (a : Fin (m + 2) → ℝ) (ha : Admissible a)
    (j k : Fin (m + 2)) (hjk : j ≠ k) (tau : ℝ) (htau : 1 ≤ tau)
    (hcoord : a k = singleParameterVector (m + 2) j k tau k)
    (hdom : sectionIntegral a ≤ scalarSectionIntegral m tau) :
    Real.exp (-1) / 256000 * squaredDistance a (singleParameterVector (m + 2) j k 1) ≤
      scalarSectionIntegral m 1 - sectionIntegral a := by
  have hc := singleParameterVector_admissible (m + 2) (by omega) j k hjk tau htau
  have hv := singleParameterVector_admissible (m + 2) (by omega) j k hjk 1 (by norm_num)
  let r := (Real.sqrt (normalDenominator (m + 2) 1))⁻¹
  have hrest : ∀ i, i ≠ k → singleParameterVector (m + 2) j k 1 i = r := by
    intro i hik
    simp [singleParameterVector,hik,r]
  have heq := same_exceptional_coordinate_same_distance a
    (singleParameterVector (m + 2) j k tau) (singleParameterVector (m + 2) j k 1)
    ha hc hv k r hrest hcoord
  rw [heq]
  have hh := singleParameter_uniform_quadratic_stability m hm j k hjk tau htau
  linarith

#print axioms same_exceptional_coordinate_same_distance
#print axioms singleParameter_uniform_quadratic_stability
#print axioms fiber_uniform_stability_of_domination

end SectionProof
