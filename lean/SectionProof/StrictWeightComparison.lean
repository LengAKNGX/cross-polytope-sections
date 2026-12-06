module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false
open MeasureTheory

namespace SectionProof

/-- Strict covariance inequality under strictly antitone weighting. -/
theorem strict_antitone_weighted_expectation
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (V : α → ℝ) (R : ℝ → ℝ)
    (hV : Integrable V μ)
    (hR : Integrable (fun x => R (V x)) μ)
    (hVR : Integrable (fun x => V x * R (V x)) μ)
    (hVnonneg : ∀ x, 0 ≤ V x)
    (hanti : StrictAntiOn R (Set.Ici 0))
    (hneq : μ {x | V x ≠ ∫ y, V y ∂μ} ≠ 0) :
    (∫ x, V x * R (V x) ∂μ) <
      (∫ x, V x ∂μ) * (∫ x, R (V x) ∂μ) := by
  let c := ∫ x, V x ∂μ
  have hc : 0 ≤ c := integral_nonneg hVnonneg
  let f := fun x => V x * R (V x) - c * R (V x)
  let g := fun x => R c * V x - R c * c
  have hf : Integrable f μ := hVR.sub (hR.const_mul c)
  have hg : Integrable g μ := (hV.const_mul (R c)).sub (integrable_const _)
  have hgap (x : α) : 0 ≤ g x - f x := by
    by_cases hx : V x ≤ c
    · have hr : R c ≤ R (V x) := hanti.antitoneOn (hVnonneg x) hc hx
      have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hr)
      dsimp [f, g]
      nlinarith
    · have hcx : c ≤ V x := le_of_lt (lt_of_not_ge hx)
      have hr : R (V x) ≤ R c := hanti.antitoneOn hc (hVnonneg x) hcx
      have hh := mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr hr)
      dsimp [f, g]
      nlinarith
  have hgap_strict (x : α) (hx : V x ≠ c) : 0 < g x - f x := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hr : R c < R (V x) := hanti (hVnonneg x) hc hlt
      have hh := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hr)
      dsimp [f, g]
      nlinarith
    · have hr : R (V x) < R c := hanti hc (hVnonneg x) hgt
      have hh := mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hr)
      dsimp [f, g]
      nlinarith
  have hsupp : μ (Function.support (fun x => g x - f x)) ≠ 0 := by
    intro hz
    apply hneq
    apply measure_mono_null ?_ hz
    intro x hx
    exact ne_of_gt (hgap_strict x hx)
  have hp : 0 < ∫ x, g x - f x ∂μ :=
    (integral_pos_iff_support_of_nonneg hgap (hg.sub hf)).2 (pos_iff_ne_zero.mpr hsupp)
  have hleft_eq : (∫ x, f x ∂μ) =
      (∫ x, V x * R (V x) ∂μ) - c * (∫ x, R (V x) ∂μ) := by
    dsimp [f]
    rw [integral_sub hVR (hR.const_mul c), integral_const_mul]
  have hright_eq : (∫ x, g x ∂μ) = 0 := by
    dsimp [g]
    rw [integral_sub (hV.const_mul (R c)) (integrable_const _),
      integral_const_mul, integral_const]
    simp [c]
  rw [integral_sub hg hf, hleft_eq, hright_eq] at hp
  dsimp [c] at hp
  linarith

#print axioms strict_antitone_weighted_expectation

end SectionProof




