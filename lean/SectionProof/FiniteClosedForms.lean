module

public import SectionProof.FiniteBaseIntegrals
public import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def finiteP (m : ℕ) (c : ℝ) : ℝ :=
  match m with
  | 1 => 1
  | 2 => (1 / 2 : ℝ) + c
  | 3 => (3 / 8 : ℝ) + (9 / 8 : ℝ) * c + c ^ 2
  | 4 => (5 / 16 : ℝ) + (5 / 4 : ℝ) * c + (29 / 16 : ℝ) * c ^ 2 + c ^ 3
  | 5 => (35 / 128 : ℝ) + (175 / 128 : ℝ) * c + (345 / 128 : ℝ) * c ^ 2 + (325 / 128 : ℝ) * c ^ 3 + c ^ 4
  | 6 => (63 / 256 : ℝ) + (189 / 128 : ℝ) * c + (469 / 128 : ℝ) * c ^ 2 + (609 / 128 : ℝ) * c ^ 3 + (843 / 256 : ℝ) * c ^ 4 + c ^ 5
  | 7 => (231 / 1024 : ℝ) + (1617 / 1024 : ℝ) * c + (2415 / 512 : ℝ) * c ^ 2 + (3969 / 512 : ℝ) * c ^ 3 + (7651 / 1024 : ℝ) * c ^ 4 + (4165 / 1024 : ℝ) * c ^ 5 + c ^ 6
  | 8 => (429 / 2048 : ℝ) + (429 / 256 : ℝ) * c + (11979 / 2048 : ℝ) * c ^ 2 + (1485 / 128 : ℝ) * c ^ 3 + (29115 / 2048 : ℝ) * c ^ 4 + (2781 / 256 : ℝ) * c ^ 5 + (9949 / 2048 : ℝ) * c ^ 6 + c ^ 7
  | _ => 0

theorem finiteP_recurrence (m : ℕ) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (c : ℝ) :
    (c - 1) * finiteP (m + 1) c = c ^ 2 * finiteP m c - baseRatio (m + 1) * (c + 1) ^ m := by
  interval_cases m <;> norm_num [finiteP, baseRatio] <;> ring

theorem finiteP_at_one (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    finiteP m 1 = (2 : ℝ) ^ m * baseRatio (m + 1) := by
  interval_cases m <;> norm_num [finiteP, baseRatio]

theorem partialIntegral_finite_closed (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (c : ℝ) (hc : 1 < c) :
    partialIntegral m c = (Real.pi / 2) * finiteP m c / (c + 1) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m; simpa [finiteP] using partialIntegral_one c hc
    · have hmpos : 1 ≤ m := by omega
      have hmprev : m ≤ 8 := by omega
      have hr := partialIntegral_recurrence m c (by linarith)
      rw [ih hmpos hmprev, baseMoment_closed (m + 1) (by omega)] at hr
      have hP := finiteP_recurrence m hmpos (by omega) c
      have hcoef : 0 < c ^ 2 - 1 := by nlinarith
      apply mul_left_cancel₀ hcoef.ne'
      rw [hr]
      calc
        _ = (Real.pi / 2) * (c ^ 2 * finiteP m c - baseRatio (m + 1) * (c + 1) ^ m) / (c + 1) ^ m := by
          field_simp
        _ = (Real.pi / 2) * ((c - 1) * finiteP (m + 1) c) / (c + 1) ^ m := by rw [hP]
        _ = _ := by field_simp; rw [pow_succ]; ring

theorem partialIntegral_at_one (m : ℕ) : partialIntegral m 1 = baseMoment (m + 1) := by
  unfold partialIntegral baseMoment
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [one_pow, one_mul, pow_succ]
  ring

theorem partialIntegral_finite_closed_ge (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (c : ℝ) (hc : 1 ≤ c) :
    partialIntegral m c = (Real.pi / 2) * finiteP m c / (c + 1) ^ m := by
  by_cases heq : c = 1
  · subst c
    rw [partialIntegral_at_one, baseMoment_closed (m + 1) (by omega), finiteP_at_one m hm1 hm8]
    norm_num only [one_add_one_eq_two]
    field_simp
  · exact partialIntegral_finite_closed m hm1 hm8 c (lt_of_le_of_ne hc (Ne.symm heq))

#print axioms partialIntegral_finite_closed_ge

end SectionProof


