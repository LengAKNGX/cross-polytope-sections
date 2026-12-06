module

public import SectionProof.FiberGeometry

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

/-- This is a DEFINITION of the remaining formalization target, not an axiom
and not a theorem proved by the present module. Its paper proof is supplied
separately. Every theorem below that needs it has an explicit hFiber argument. -/
def FiberEnvelopeStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ a : Fin (m + 2) → ℝ, Admissible a →
    ∀ k : Fin (m + 2), a k < 0 → (∀ i, i ≠ k → 0 < a i) →
      ∃ j : Fin (m + 2), ∃ tau : ℝ, j ≠ k ∧ 1 ≤ tau ∧
        a k = singleParameterVector (m + 2) j k tau k ∧
        sectionIntegral a ≤ scalarSectionIntegral m tau

theorem squaredDistance_neg_right {n : ℕ} (a b : Fin n → ℝ) :
    squaredDistance a (fun i => -b i) = squaredDistance (fun i => -a i) b := by
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem squaredDistance_neg_both {n : ℕ} (a b : Fin n → ℝ) :
    squaredDistance (fun i => -a i) (fun i => -b i) = squaredDistance a b := by
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem squaredDistance_triangle_two {n : ℕ} (a b c : Fin n → ℝ) :
    squaredDistance a c ≤ 2 * squaredDistance a b + 2 * squaredDistance b c := by
  calc
    squaredDistance a c ≤ ∑ i, (2 * (a i - b i) ^ 2 + 2 * (b i - c i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [sq_nonneg ((a i - b i) - (b i - c i))]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; rfl

theorem maxSectionValue_add_two (m : ℕ) (hm : 4 ≤ m) :
    maxSectionValue (m + 2) = scalarSectionIntegral m 1 := by
  unfold maxSectionValue
  rw [ite_eq_right (by omega : ¬m + 2 < 6),oneLarge_integral_scalar_one (m + 2) (by omega)]
  simp

theorem single_sign_stability_of_fiber_envelope (hFiber : FiberEnvelopeStatement)
    (m : ℕ) (hm : 4 ≤ m) (a : Fin (m + 2) → ℝ) (ha : Admissible a)
    (hanz : ∀ i, a i ≠ 0) (k : Fin (m + 2)) (hsign : ∀ i, i ≠ k → a i * a k < 0) :
    ∃ v : Fin (m + 2) → ℝ, RegularOrbit v ∧
      Real.exp (-1) / 256000 * squaredDistance a v ≤
        maxSectionValue (m + 2) - sectionIntegral a := by
  rcases lt_or_gt_of_ne (hanz k) with hk | hk
  · have hpos : ∀ i, i ≠ k → 0 < a i := by
      intro i hik
      rcases mul_neg_iff.mp (hsign i hik) with h | h
      · exact h.1
      · exact False.elim ((not_lt_of_gt hk) h.2)
    obtain ⟨j,tau,hjk,htau,hcoord,hdom⟩ := hFiber m (by omega) a ha k hk hpos
    refine ⟨singleParameterVector (m + 2) j k 1,⟨j,k,hjk,Or.inl rfl⟩,?_⟩
    rw [maxSectionValue_add_two m hm]
    exact fiber_uniform_stability_of_domination m hm a ha j k hjk tau htau hcoord hdom
  · have hpos : ∀ i, i ≠ k → 0 < -a i := by
      intro i hik
      rcases mul_neg_iff.mp (hsign i hik) with h | h
      · exact False.elim ((not_lt_of_gt hk) h.2)
      · linarith [h.1]
    obtain ⟨j,tau,hjk,htau,hcoord,hdom⟩ :=
      hFiber m (by omega) (fun i => -a i) (admissible_neg a ha) k (by linarith) hpos
    refine ⟨(fun i => -singleParameterVector (m + 2) j k 1 i),⟨j,k,hjk,Or.inr rfl⟩,?_⟩
    have hh := fiber_uniform_stability_of_domination m hm (fun i => -a i)
      (admissible_neg a ha) j k hjk tau htau hcoord hdom
    rw [sectionIntegral_neg] at hh
    rw [squaredDistance_neg_right,maxSectionValue_add_two m hm]
    exact hh

/-- CONDITIONAL final assembly. hFiber remains explicit; this theorem must not
be reported as an unconditional Lean proof of uniform orbit stability. -/
theorem uniform_orbit_stability_of_fiber_envelope (hFiber : FiberEnvelopeStatement)
    (m : ℕ) (hm : 4 ≤ m) (a : Fin (m + 2) → ℝ) (ha : Admissible a) :
    ∃ v : Fin (m + 2) → ℝ, ExtremalOrbit v ∧
      Real.exp (-1) / 519200 *
        min (squaredDistance a v) (squaredDistance a (fun i => -v i)) ≤
          maxSectionValue (m + 2) - sectionIntegral a := by
  obtain ⟨b,hb,hbn,⟨k,hbs⟩,hI,hfirst⟩ :=
    uniform_global_vector_first_reduction (m + 2) (by omega) a ha
  obtain ⟨v,hv,hsecond⟩ := single_sign_stability_of_fiber_envelope hFiber m hm b hb hbn k hbs
  have hE : ExtremalOrbit v := by
    unfold ExtremalOrbit
    rw [ite_eq_right (by omega : ¬m + 2 < 6)]
    exact hv
  refine ⟨v,hE,?_⟩
  have htri : min (squaredDistance a v) (squaredDistance a (fun i => -v i)) ≤
      2 * min (squaredDistance a b) (squaredDistance a (fun i => -b i)) + 2 * squaredDistance b v := by
    by_cases hd : squaredDistance a b ≤ squaredDistance a (fun i => -b i)
    · rw [min_eq_left hd]
      exact (min_le_left _ _).trans (squaredDistance_triangle_two a b v)
    · rw [min_eq_right (le_of_not_ge hd)]
      have ht := squaredDistance_triangle_two a (fun i => -b i) (fun i => -v i)
      rw [squaredDistance_neg_both] at ht
      exact (min_le_right _ _).trans ht
  have htriE := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-1)).le
  nlinarith [hfirst,hsecond,htriE]

#print axioms single_sign_stability_of_fiber_envelope
#print axioms uniform_orbit_stability_of_fiber_envelope

end SectionProof
