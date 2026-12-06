module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace SectionProof

/-- The original one-dimensional integral; no inequality is assumed here. -/
noncomputable def sectionIntegral {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), ∏ i, (1 + (a i) ^ 2 * t ^ 2)⁻¹

def Admissible {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∑ i, a i) = 0 ∧ (∑ i, (a i) ^ 2) = 1

noncomputable def twoCoordinate (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then (Real.sqrt 2)⁻¹
  else if i.val = 1 then -(Real.sqrt 2)⁻¹ else 0

noncomputable def oneLarge (n : ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 = n then -Real.sqrt (((n : ℝ) - 1) / n)
  else (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)))⁻¹

/-- This is the full maximization assertion, as a definition, NOT a proved theorem.
The structure reductions and analytic bridges must be formalized before it can
be claimed that the original conjecture has passed Lean. -/
def SectionMaximumConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℝ, Admissible a →
    sectionIntegral a ≤
      sectionIntegral (if n < 6 then twoCoordinate n else oneLarge n)

/-- The genuine n=2 instance can be checked without any analytic assumptions. -/
theorem dimension_two (a : Fin 2 → ℝ) (ha : Admissible a) :
    sectionIntegral a = sectionIntegral (twoCoordinate 2) := by
  have hz : a 0 + a 1 = 0 := by simpa [Admissible, Fin.sum_univ_two] using ha.1
  have hn : (a 0) ^ 2 + (a 1) ^ 2 = 1 := by
    simpa [Admissible, Fin.sum_univ_two] using ha.2
  have hneg : a 1 = -a 0 := by linarith
  have h0 : (a 0) ^ 2 = 1 / 2 := by rw [hneg] at hn; nlinarith
  have h1 : (a 1) ^ 2 = 1 / 2 := by nlinarith
  have hsqrt : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hu : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, hsqrt]
    norm_num
  unfold sectionIntegral
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp [Fin.prod_univ_two, twoCoordinate, h0, h1, hu]

#print axioms dimension_two

end SectionProof






