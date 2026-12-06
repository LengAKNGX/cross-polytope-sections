module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open MeasureTheory

namespace SectionProof

/-- Antitone likelihood weighting decreases a nonnegative variable's expectation.
All integrability conditions are explicit, rather than hidden in a normalization.
-/
theorem antitone_weighted_expectation
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (V : α → ℝ) (R : ℝ → ℝ)
    (hV : Integrable V μ)
    (hR : Integrable (fun x => R (V x)) μ)
    (hVR : Integrable (fun x => V x * R (V x)) μ)
    (hVnonneg : ∀ x, 0 ≤ V x)
    (hanti : AntitoneOn R (Set.Ici 0)) :
    (∫ x, V x * R (V x) ∂μ) ≤
      (∫ x, V x ∂μ) * (∫ x, R (V x) ∂μ) := by
  let c := ∫ x, V x ∂μ
  have hc : 0 ≤ c := integral_nonneg hVnonneg
  have hcmp (x : α) :
      V x * R (V x) - c * R (V x) ≤ R c * V x - R c * c := by
    by_cases hx : V x ≤ c
    · have hr : R c ≤ R (V x) := hanti (hVnonneg x) hc hx
      have hh : 0 ≤ (c - V x) * (R (V x) - R c) :=
        mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hr)
      nlinarith
    · have hcx : c ≤ V x := le_of_lt (lt_of_not_ge hx)
      have hr : R (V x) ≤ R c := hanti hc (hVnonneg x) hcx
      have hh : 0 ≤ (V x - c) * (R c - R (V x)) :=
        mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr hr)
      nlinarith
  have hleft : Integrable (fun x => V x * R (V x) - c * R (V x)) μ :=
    hVR.sub (hR.const_mul c)
  have hright : Integrable (fun x => R c * V x - R c * c) μ :=
    (hV.const_mul (R c)).sub (integrable_const _)
  have hi := integral_mono hleft hright hcmp
  have hleft_eq :
      (∫ x, V x * R (V x) - c * R (V x) ∂μ) =
        (∫ x, V x * R (V x) ∂μ) - c * (∫ x, R (V x) ∂μ) := by
    rw [integral_sub hVR (hR.const_mul c), integral_const_mul]
  have hright_eq : (∫ x, R c * V x - R c * c ∂μ) = 0 := by
    rw [integral_sub (hV.const_mul (R c)) (integrable_const _),
      integral_const_mul, integral_const]
    simp [c]
  rw [hleft_eq, hright_eq] at hi
  dsimp [c] at hi
  linarith

#print axioms antitone_weighted_expectation

end SectionProof



