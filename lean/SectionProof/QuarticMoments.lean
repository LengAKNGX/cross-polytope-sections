module

public import SectionProof.ScalarReduction
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def quarticPolynomial (R t : ℝ) : ℝ := 1 + R * t ^ 2 + t ^ 4

theorem quarticPolynomial_lower (R t : ℝ) (hR : 2 ≤ R) :
    (1 + t ^ 2) ^ 2 ≤ quarticPolynomial R t := by
  have hh := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg t)
  unfold quarticPolynomial
  nlinarith

theorem quarticPolynomial_pos (R t : ℝ) (hR : 2 ≤ R) : 0 < quarticPolynomial R t :=
  (by positivity : 0 < (1 + t ^ 2) ^ 2).trans_le (quarticPolynomial_lower R t hR)

theorem integrable_quartic_moment (R : ℝ) (hR : 2 ≤ R) (k : ℕ) (hk : k ≤ 3) :
    Integrable (fun t : ℝ => t ^ (2 * k) / (quarticPolynomial R t) ^ 2) := by
  have hc : Continuous (fun t : ℝ => t ^ (2 * k) / (quarticPolynomial R t) ^ 2) := by
    apply Continuous.div₀
    · fun_prop
    · unfold quarticPolynomial; fun_prop
    · intro t; exact (pow_pos (quarticPolynomial_pos R t hR) 2).ne'
  apply (integrable_rational_moment k 4 (by omega)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hn : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  have hD : (1 + t ^ 2) ^ 4 ≤ (quarticPolynomial R t) ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity) (quarticPolynomial_lower R t hR) 2
    simpa only [← pow_mul] using hh
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (by positivity))]
  exact div_le_div_of_nonneg_left hn (by positivity) hD

/-- Inversion substitution on the positive half-line, with its actual Jacobian. -/
theorem integral_Ioi_inv_substitution (g : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * g t⁻¹) = ∫ t in Ioi (0 : ℝ), g t := by
  have himage : (fun t : ℝ => t⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact inv_pos.mpr hx
    · intro ht
      exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : t ∈ Ioi (0 : ℝ)) => (hasDerivAt_inv ht.ne').hasDerivWithinAt)
    (fun x _ y _ h => inv_injective h) g
  rw [himage] at hh
  have habs (t : ℝ) : |t ^ 2| = t ^ 2 := abs_of_nonneg (sq_nonneg t)
  simpa only [abs_neg, abs_inv, habs, smul_eq_mul] using hh.symm

theorem quartic_moment_inversion (R : ℝ) (hR : 2 ≤ R) :
    (∫ t in Ioi (0 : ℝ), t ^ 2 / (quarticPolynomial R t) ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ 4 / (quarticPolynomial R t) ^ 2 := by
  have hh := integral_Ioi_inv_substitution (fun t => t ^ 2 / (quarticPolynomial R t) ^ 2)
  calc
    _ = ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * (t⁻¹ ^ 2 / (quarticPolynomial R t⁻¹) ^ 2) := hh.symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      unfold quarticPolynomial
      simp only [inv_pow]
      field_simp [ht.ne'] <;> ring

theorem hasDerivAt_quartic_primitive (R t : ℝ) (hR : 2 ≤ R) :
    HasDerivAt (fun x : ℝ => x ^ 3 / quarticPolynomial R x)
      ((3 * t ^ 2 + R * t ^ 4 - t ^ 6) / (quarticPolynomial R t) ^ 2) t := by
  have hd := ((hasDerivAt_const t (1 : ℝ)).fun_add
    (((hasDerivAt_id t).fun_pow 2).const_mul R)).fun_add ((hasDerivAt_id t).fun_pow 4)
  convert ((hasDerivAt_id t).fun_pow 3).fun_div hd (quarticPolynomial_pos R t hR).ne' using 1
  · ext x; rfl
  · unfold quarticPolynomial
    norm_num
    field_simp <;> ring

theorem quartic_primitive_tendsto (R : ℝ) (hR : 2 ≤ R) :
    Tendsto (fun t : ℝ => t ^ 3 / quarticPolynomial R t) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun t : ℝ => 1 / t)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (pow_nonneg (by linarith) 3) (quarticPolynomial_pos R t hR).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    apply (div_le_div_iff₀ (quarticPolynomial_pos R t hR) (by linarith : 0 < t)).2
    unfold quarticPolynomial
    have hh := mul_nonneg (by linarith : 0 ≤ R) (sq_nonneg t)
    nlinarith
  · exact tendsto_const_nhds.div_atTop tendsto_id

/-- The exact second moment of the symmetric quartic prototype is R+3. -/
theorem quartic_moment_recurrence (R : ℝ) (hR : 2 ≤ R) :
    (∫ t in Ioi (0 : ℝ), t ^ 6 / (quarticPolynomial R t) ^ 2) =
      (R + 3) * (∫ t in Ioi (0 : ℝ), t ^ 4 / (quarticPolynomial R t) ^ 2) := by
  have h2 : IntegrableOn (fun t : ℝ => t ^ 2 / (quarticPolynomial R t) ^ 2) (Ioi 0) :=
    (integrable_quartic_moment R hR 1 (by omega)).integrableOn
  have h4 : IntegrableOn (fun t : ℝ => t ^ 4 / (quarticPolynomial R t) ^ 2) (Ioi 0) :=
    (integrable_quartic_moment R hR 2 (by omega)).integrableOn
  have h6 : IntegrableOn (fun t : ℝ => t ^ 6 / (quarticPolynomial R t) ^ 2) (Ioi 0) :=
    (integrable_quartic_moment R hR 3 (by omega)).integrableOn
  have hsum : IntegrableOn (fun t : ℝ => 3 * (t ^ 2 / (quarticPolynomial R t) ^ 2) +
      R * (t ^ 4 / (quarticPolynomial R t) ^ 2)) (Ioi 0) := (h2.const_mul 3).add (h4.const_mul R)
  have he : (fun t : ℝ => (3 * t ^ 2 + R * t ^ 4 - t ^ 6) / (quarticPolynomial R t) ^ 2) =
      (fun t => (3 * (t ^ 2 / (quarticPolynomial R t) ^ 2) +
        R * (t ^ 4 / (quarticPolynomial R t) ^ 2)) - t ^ 6 / (quarticPolynomial R t) ^ 2) := by
    ext t; ring
  have hdint : IntegrableOn (fun t : ℝ =>
      (3 * t ^ 2 + R * t ^ 4 - t ^ 6) / (quarticPolynomial R t) ^ 2) (Ioi 0) := by
    rw [he]
    exact hsum.sub h6
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ht : t ∈ Ici (0 : ℝ)) => hasDerivAt_quartic_primitive R t hR)
    hdint (quartic_primitive_tendsto R hR)
  rw [he, integral_sub hsum h6, integral_add (h2.const_mul _) (h4.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  simp only [zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero] at hh
  rw [quartic_moment_inversion R hR] at hh
  linarith

#print axioms integrable_quartic_moment
#print axioms quartic_moment_inversion
#print axioms quartic_moment_recurrence

end SectionProof

