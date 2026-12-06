module

public import SectionProof.QuarticMoments
public import SectionProof.IntegralMomentComparison

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def twoFactorMoment (b tau : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * k) / ((1 + b ^ 2 * t ^ 2) * (1 + tau ^ 2 * t ^ 2)) ^ 2

theorem twoFactor_shape (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) :
    2 ≤ (b ^ 2 + tau ^ 2) / (b * tau) := by
  apply (le_div_iff₀ (mul_pos (by linarith : 0 < b) (by linarith : 0 < tau))).2
  nlinarith [sq_nonneg (b - tau)]

theorem twoFactor_polynomial_scaling (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) (t : ℝ) :
    (1 + b ^ 2 * t ^ 2) * (1 + tau ^ 2 * t ^ 2) =
      quarticPolynomial ((b ^ 2 + tau ^ 2) / (b * tau)) (Real.sqrt (b * tau) * t) := by
  have hq : 0 < b * tau := mul_pos (by linarith) (by linarith)
  have hC : (Real.sqrt (b * tau)) ^ 2 = b * tau := Real.sq_sqrt hq.le
  unfold quarticPolynomial
  rw [mul_pow, show (Real.sqrt (b * tau) * t) ^ 4 = ((Real.sqrt (b * tau)) ^ 2) ^ 2 * t ^ 4 by ring]
  rw [hC]
  field_simp; ring

theorem twoFactorMoment_scaling (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) (k : ℕ) (t : ℝ) :
    twoFactorMoment b tau k t = (Real.sqrt (b * tau))⁻¹ ^ (2 * k) *
      ((Real.sqrt (b * tau) * t) ^ (2 * k) /
        (quarticPolynomial ((b ^ 2 + tau ^ 2) / (b * tau)) (Real.sqrt (b * tau) * t)) ^ 2) := by
  have hC : Real.sqrt (b * tau) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))).ne'
  unfold twoFactorMoment
  rw [twoFactor_polynomial_scaling b tau hb htau]
  rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC, one_pow, one_mul]

theorem integrable_twoFactorMoment (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau)
    (k : ℕ) (hk : k ≤ 3) : Integrable (twoFactorMoment b tau k) := by
  have hC : Real.sqrt (b * tau) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))).ne'
  have hh := ((integrable_quartic_moment _ (twoFactor_shape b tau hb htau) k hk).comp_mul_left' hC).const_mul
    ((Real.sqrt (b * tau))⁻¹ ^ (2 * k))
  simpa only [← twoFactorMoment_scaling b tau hb htau] using hh

theorem integral_twoFactorMoment_scaling (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), twoFactorMoment b tau k t) =
      (Real.sqrt (b * tau))⁻¹ ^ (2 * k) * (Real.sqrt (b * tau))⁻¹ *
      (∫ t in Ioi (0 : ℝ), t ^ (2 * k) / (quarticPolynomial ((b ^ 2 + tau ^ 2) / (b * tau)) t) ^ 2) := by
  simp_rw [twoFactorMoment_scaling b tau hb htau]
  have hpos : 0 < Real.sqrt (b * tau) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  rw [integral_const_mul, integral_comp_mul_left_Ioi
    (fun t : ℝ => t ^ (2 * k) / (quarticPolynomial ((b ^ 2 + tau ^ 2) / (b * tau)) t) ^ 2) 0 hpos]
  simp only [mul_zero, smul_eq_mul, mul_assoc]

theorem twoFactorMoment_recurrence (b tau : ℝ) (hb : 1 ≤ b) (htau : 1 ≤ tau) :
    (∫ t in Ioi (0 : ℝ), twoFactorMoment b tau 3 t) =
      (((b ^ 2 + tau ^ 2) / (b * tau) + 3) / (b * tau)) *
        (∫ t in Ioi (0 : ℝ), twoFactorMoment b tau 2 t) := by
  rw [integral_twoFactorMoment_scaling b tau hb htau 3,
    integral_twoFactorMoment_scaling b tau hb htau 2]
  norm_num only [Nat.reduceMul]
  rw [quartic_moment_recurrence _ (twoFactor_shape b tau hb htau)]
  have hq : 0 < b * tau := mul_pos (by linarith) (by linarith)
  have hC : (Real.sqrt (b * tau)) ^ 2 = b * tau := Real.sq_sqrt hq.le
  have h4 : (Real.sqrt (b * tau))⁻¹ ^ 4 = ((b * tau)⁻¹) ^ 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, inv_pow, hC]
  have h6 : (Real.sqrt (b * tau))⁻¹ ^ 6 = ((b * tau)⁻¹) ^ 3 := by
    rw [show 6 = 2 * 3 by decide, pow_mul, inv_pow, hC]
  rw [h4, h6]
  ring

#print axioms twoFactorMoment_recurrence

end SectionProof

