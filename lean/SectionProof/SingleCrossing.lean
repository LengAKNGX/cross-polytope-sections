module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false
open MeasureTheory

namespace SectionProof

/-- A single-crossing signed kernel retains positive integral after decreasing weighting. -/
theorem single_crossing_integral_pos
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K R : α → ℝ) (c : ℝ)
    (hK : Integrable K μ)
    (hKR : Integrable (fun x => K x * R x) μ)
    (hc : 0 < c) (hpos : 0 < ∫ x, K x ∂μ)
    (hcmp : ∀ x, (0 ≤ K x → c ≤ R x) ∧ (K x ≤ 0 → R x ≤ c)) :
    0 < ∫ x, K x * R x ∂μ := by
  have hpoint (x : α) : K x * c ≤ K x * R x := by
    by_cases hx : 0 ≤ K x
    · exact mul_le_mul_of_nonneg_left ((hcmp x).1 hx) hx
    · exact mul_le_mul_of_nonpos_left ((hcmp x).2 (le_of_lt (lt_of_not_ge hx)))
        (le_of_lt (lt_of_not_ge hx))
  have hi := integral_mono (hK.mul_const c) hKR hpoint
  rw [integral_mul_const] at hi
  exact lt_of_lt_of_le (mul_pos hpos hc) hi

#print axioms single_crossing_integral_pos

end SectionProof



