module

public import SectionProof.UniformFirstReduction

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem quantitative_threshold_overlap (m : ℝ) (hm : 9 ≤ m) :
    m ^ 2 / ((19 / 20 : ℝ) * (m - 1) - 5) <
      ((19 / 20 : ℝ) * (m - 1)) * (2 * m + 3) / 5 := by
  have hd : 0 < (19 / 20 : ℝ) * (m - 1) - 5 := by linarith
  have hk : 0 ≤ m - 9 := by linarith
  have hc : 0 ≤ (m - 9) ^ 3 := pow_nonneg hk 3
  have hp : 0 < 722 * m ^ 3 - 6161 * m ^ 2 - 3344 * m + 6783 := by
    nlinarith [sq_nonneg (m - 9)]
  apply (div_lt_iff₀ hd).2
  nlinarith

theorem two_moment_bounds_quantitative (m q E : ℝ) (hm : 9 ≤ m) (hq : 0 < q)
    (hfirst : E ≤ 5 * q / (2 * m + 3)) (hsecond : E ≤ 5 + m ^ 2 / q) :
    E ≤ (19 / 20 : ℝ) * (m - 1) := by
  have hd : 0 < (19 / 20 : ℝ) * (m - 1) - 5 := by linarith
  have hden : 0 < 2 * m + 3 := by linarith
  have hover := quantitative_threshold_overlap m hm
  by_cases hqB : q ≤ m ^ 2 / ((19 / 20 : ℝ) * (m - 1) - 5)
  · have hqA := hqB.trans_lt hover
    have hb : 5 * q / (2 * m + 3) < (19 / 20 : ℝ) * (m - 1) := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    exact (hfirst.trans_lt hb).le
  · have hBq := lt_of_not_ge hqB
    have hmul := (div_lt_iff₀ hd).1 hBq
    have hdiv : m ^ 2 / q < (19 / 20 : ℝ) * (m - 1) - 5 := by
      apply (div_lt_iff₀ hq).2
      nlinarith
    linarith

theorem actual_moment_quantitative_margin (m : ℕ) (hm : 9 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    derivativeScaledMoment m tau ≤ (19 / 20 : ℝ) * ((m : ℝ) - 1) := by
  obtain ⟨h1,h2⟩ := actual_two_moment_bounds m tau htau
  apply two_moment_bounds_quantitative m _ _ (by exact_mod_cast hm) _ h1 h2
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  exact mul_pos (by linarith) (by linarith)

noncomputable def scalarShapeError (m : ℕ) (tau : ℝ) : ℝ :=
  (tau - 1) ^ 2 / scalarDenominator m tau

theorem scalarShapeError_nonneg (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) :
    0 ≤ scalarShapeError m tau := by
  unfold scalarShapeError
  exact div_nonneg (sq_nonneg _) (scalarDenominator_pos m hm tau).le

theorem scalarShapeError_le_one (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    scalarShapeError m tau ≤ 1 := by
  unfold scalarShapeError
  apply (div_le_one (scalarDenominator_pos m hm tau)).2
  unfold scalarDenominator
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  nlinarith [sq_nonneg (tau + (m : ℝ))]

theorem scalarShapeError_at_m (m : ℕ) (hm : 9 ≤ m) :
    (1 / 10 : ℝ) ≤ scalarShapeError m m := by
  unfold scalarShapeError
  apply (le_div_iff₀ (scalarDenominator_pos m (by omega) m)).2
  unfold scalarDenominator
  have hmr : (9 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [sq_nonneg ((m : ℝ) - 9)]

theorem scalarShapeError_one (m : ℕ) : scalarShapeError m 1 = 0 := by
  simp [scalarShapeError]

theorem hasDerivAt_scalarShapeError (m : ℕ) (hm : 1 ≤ m) (tau : ℝ) :
    HasDerivAt (scalarShapeError m)
      (2 * ((m : ℝ) + 2) * (tau + (m : ℝ)) * (tau - 1) / (scalarDenominator m tau) ^ 2) tau := by
  have hnum := (((hasDerivAt_id tau).sub_const 1).fun_pow 2)
  have hden := ((((hasDerivAt_id tau).add_const (m : ℝ)).fun_pow 2).add
    ((hasDerivAt_id tau).fun_pow 2)).add_const (m : ℝ)
  convert hnum.div hden (scalarDenominator_pos m hm tau).ne' using 1
  · ext t; rfl
  · dsimp [scalarDenominator]
    field_simp
    ring

#print axioms actual_moment_quantitative_margin
#print axioms hasDerivAt_scalarShapeError

end SectionProof
