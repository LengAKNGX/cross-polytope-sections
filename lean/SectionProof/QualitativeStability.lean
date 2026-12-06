module

public import SectionProof.ExtremizerRigidity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def squaredDistance {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, (a i - b i) ^ 2
noncomputable def maxSectionValue (n : ℕ) : ℝ :=
  sectionIntegral (if n < 6 then twoCoordinate n else oneLarge n)

theorem squaredDistance_self {n : ℕ} (a : Fin n → ℝ) : squaredDistance a a = 0 := by
  simp [squaredDistance]

theorem continuous_squaredDistance_left {n : ℕ} (b : Fin n → ℝ) :
    Continuous (fun a : Fin n → ℝ => squaredDistance a b) := by
  unfold squaredDistance
  fun_prop

/-- Every sufficiently near-maximizer lies in an arbitrarily small Euclidean neighborhood
of the complete extremizer orbit. This is qualitative; delta is not asserted explicit. -/
theorem near_maximum_orbit_stability (n : ℕ) (hn : 2 ≤ n) (eps : ℝ) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ a : Fin n → ℝ, Admissible a →
      maxSectionValue n - sectionIntegral a < delta →
        ∃ b : Fin n → ℝ, ExtremalOrbit b ∧ squaredDistance a b < eps := by
  classical
  let U : Set (Fin n → ℝ) := {a | ∃ b : Fin n → ℝ, ExtremalOrbit b ∧ squaredDistance a b < eps}
  have hU : IsOpen U := by
    have he : U = ⋃ b : Fin n → ℝ, ⋃ (_h : ExtremalOrbit b), {a | squaredDistance a b < eps} := by
      ext a
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      rfl
    rw [he]
    exact isOpen_iUnion (fun b => isOpen_iUnion (fun _h =>
      isOpen_lt (continuous_squaredDistance_left b) continuous_const))
  let B : Set (Fin n → ℝ) := {a | Admissible a} \ U
  have hB : IsCompact B := by
    apply (isCompact_admissible n).of_isClosed_subset
    · exact (isClosed_admissible n).inter hU.isClosed_compl
    · intro a ha; exact ha.1
  by_cases hne : B.Nonempty
  · obtain ⟨amax, hamax, hmax⟩ := hB.exists_isMaxOn hne
      ((continuousOn_sectionIntegral n).mono (by intro a ha; exact ha.1))
    have hle : sectionIntegral amax ≤ maxSectionValue n := sectionMaximumConjecture_proved n hn amax hamax.1
    have hneq : sectionIntegral amax ≠ maxSectionValue n := by
      intro heq
      have ho := (integral_eq_max_iff_orbit n hn amax hamax.1).1 heq
      exact hamax.2 ⟨amax, ho, by rw [squaredDistance_self]; exact heps⟩
    have hlt : sectionIntegral amax < maxSectionValue n := lt_of_le_of_ne hle hneq
    refine ⟨maxSectionValue n - sectionIntegral amax, sub_pos.mpr hlt, ?_⟩
    intro a ha hgap
    by_cases haU : a ∈ U
    · exact haU
    · have hIa := hmax (show a ∈ B from ⟨ha, haU⟩)
      change sectionIntegral a ≤ sectionIntegral amax at hIa
      exact False.elim (by linarith)
  · refine ⟨1, by norm_num, ?_⟩
    intro a ha _hgap
    have haU : a ∈ U := by
      by_contra hh
      exact hne ⟨a, ha, hh⟩
    exact haU

/-- Uniform positive deficit outside any fixed neighborhood of the extremizer orbit. -/
theorem positive_gap_away_from_orbit (n : ℕ) (hn : 2 ≤ n) (eps : ℝ) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ a : Fin n → ℝ, Admissible a →
      (∀ b : Fin n → ℝ, ExtremalOrbit b → eps ≤ squaredDistance a b) →
        sectionIntegral a ≤ maxSectionValue n - delta := by
  obtain ⟨delta, hd, hstab⟩ := near_maximum_orbit_stability n hn eps heps
  refine ⟨delta, hd, ?_⟩
  intro a ha hfar
  by_contra hh
  have hgap : maxSectionValue n - sectionIntegral a < delta := by linarith
  obtain ⟨b, ho, hclose⟩ := hstab a ha hgap
  exact not_lt_of_ge (hfar b ho) hclose

#print axioms near_maximum_orbit_stability
#print axioms positive_gap_away_from_orbit

end SectionProof

