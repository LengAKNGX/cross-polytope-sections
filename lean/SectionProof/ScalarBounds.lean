module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

public section

set_option autoImplicit false

namespace SectionProof

/-- The elementary cubic inequality used in the likelihood-ratio comparison. -/
theorem cubic_ratio_bound (v : ℝ) (hv : 1 ≤ v) :
    27 * (v - 1) ≤ (1 + v) ^ 3 := by
  have h : 0 ≤ (v - 2) ^ 2 * (v + 7) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-- The two intervals used in the large-m argument overlap strictly. -/
theorem threshold_overlap (m : ℝ) (hm : 9 ≤ m) :
    m ^ 2 / (m - 6) < (m - 1) * (2 * m + 3) / 5 := by
  have hm6 : 0 < m - 6 := by linarith
  have hk : 0 ≤ m - 9 := by linarith
  have hk3 : 0 ≤ (m - 9) ^ 3 := pow_nonneg hk 3
  have hp : 0 < 2 * m ^ 3 - 16 * m ^ 2 - 9 * m + 18 := by
    nlinarith [sq_nonneg (m - 9)]
  apply (div_lt_iff₀ hm6).2
  nlinarith

/-- Two proved non-strict moment bounds already imply the strict target for m≥9.
This is an algebraic lemma: the moment bounds remain explicit hypotheses. -/
theorem two_moment_bounds_imply_target (m q E : ℝ) (hm : 9 ≤ m) (hq : 0 < q)
    (hfirst : E ≤ 5 * q / (2 * m + 3))
    (hsecond : E ≤ 5 + m ^ 2 / q) : E < m - 1 := by
  have hm6 : 0 < m - 6 := by linarith
  have hden : 0 < 2 * m + 3 := by linarith
  have hover := threshold_overlap m hm
  by_cases hqB : q ≤ m ^ 2 / (m - 6)
  · have hqA : q < (m - 1) * (2 * m + 3) / 5 := lt_of_le_of_lt hqB hover
    have hbound : 5 * q / (2 * m + 3) < m - 1 := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    exact lt_of_le_of_lt hfirst hbound
  · have hBq : m ^ 2 / (m - 6) < q := lt_of_not_ge hqB
    have hmul : m ^ 2 < q * (m - 6) := (div_lt_iff₀ hm6).1 hBq
    have hdiv : m ^ 2 / q < m - 6 := (div_lt_iff₀ hq).2 (by nlinarith)
    linarith

/-- This is the coefficient condition needed for m=6,7,8. -/
theorem small_m_coefficient (m : ℝ) (hm : m = 6 ∨ m = 7 ∨ m = 8) :
    2 * m ^ 2 ≤ 27 * (m + 1) := by
  rcases hm with rfl | rfl | rfl <;> norm_num

/-- Cross-multiplied strict negativity of the logarithmic derivative. -/
theorem likelihood_cross_bound (m q v : ℝ) (hm : 1 ≤ m) (hq : 0 < q)
    (hv : 1 < v) (hcoeff : 2 * m ^ 2 ≤ 27 * (m + 1)) :
    2 * m ^ 2 * (v - 1) * (q + v) <
      (m + 1) * (1 + v) * (q * (1 + v) ^ 2 + m ^ 2 * v) := by
  have hcube := cubic_ratio_bound v (le_of_lt hv)
  have hmpos : 0 < m := by linarith
  have hvm : 0 ≤ v - 1 := by linarith
  have h1 : 0 ≤ (m + 1) * (1 + v) ^ 3 - 2 * m ^ 2 * (v - 1) := by
    have ha := mul_le_mul_of_nonneg_right hcoeff hvm
    have hb := mul_le_mul_of_nonneg_left hcube (by linarith : 0 ≤ m + 1)
    nlinarith
  have h2 : 0 < (m + 1) * (1 + v) - 2 * (v - 1) := by
    have hh : 0 ≤ (m - 1) * (1 + v) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hs1 : 0 ≤ q * ((m + 1) * (1 + v) ^ 3 - 2 * m ^ 2 * (v - 1)) :=
    mul_nonneg (le_of_lt hq) h1
  have hs2 : 0 < m ^ 2 * v * ((m + 1) * (1 + v) - 2 * (v - 1)) := by
    exact mul_pos (mul_pos (sq_pos_of_pos hmpos) (by linarith)) h2
  nlinarith

/-- Pure algebra in the integration-by-parts reduction of Phi'. -/
theorem derivative_numerator_factor (m t v : ℝ) :
    (t + m) * (t - 1) * (1 + t ^ 2 * v) * (1 + v) -
        t * (t + m + 1) * (1 + (t + m) ^ 2 * v) * (1 + v) +
        (2 * t + m) * (1 + (t + m) ^ 2 * v) * (1 + t ^ 2 * v) =
      (2 * t + m) * (t - 1) * (t + m + 1) * v *
        (t * (t + m) * v - (m - 1)) := by
  ring

/-- A further polynomial identity in the threshold argument. -/
theorem threshold_polynomial_shift (k : ℝ) :
    2 * (9 + k) ^ 3 - 16 * (9 + k) ^ 2 - 9 * (9 + k) + 18 =
      2 * k ^ 3 + 38 * k ^ 2 + 189 * k + 99 := by
  ring

#print axioms cubic_ratio_bound
#print axioms threshold_overlap
#print axioms two_moment_bounds_imply_target
#print axioms likelihood_cross_bound
#print axioms derivative_numerator_factor

end SectionProof



