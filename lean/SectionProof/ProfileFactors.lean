module

public import SectionProof.StationaryProfile
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def profileFactor0 (c t : ℝ) : ℝ := c * t ^ 2 / (1 + c ^ 2 * t ^ 2)
noncomputable def profileFactor1 (c t : ℝ) : ℝ :=
  t ^ 2 * (1 - c ^ 2 * t ^ 2) / (1 + c ^ 2 * t ^ 2) ^ 2
noncomputable def profileFactor2 (c t : ℝ) : ℝ :=
  -2 * c * t ^ 4 * (3 - c ^ 2 * t ^ 2) / (1 + c ^ 2 * t ^ 2) ^ 3

theorem hasDerivAt_profileFactor0 (c t : ℝ) :
    HasDerivAt (fun x => profileFactor0 x t) (profileFactor1 c t) c := by
  have hn := (hasDerivAt_id c).mul_const (t ^ 2)
  have hd := (hasDerivAt_const c (1 : ℝ)).fun_add
    (((hasDerivAt_id c).fun_pow 2).mul_const (t ^ 2))
  convert hn.fun_div hd (by positivity : (1 + c ^ 2 * t ^ 2) ≠ 0) using 1
  · ext x; rfl
  · unfold profileFactor1
    norm_num
    field_simp
    ring

theorem hasDerivAt_profileFactor1 (c t : ℝ) :
    HasDerivAt (fun x => profileFactor1 x t) (profileFactor2 c t) c := by
  have hz := ((hasDerivAt_id c).fun_pow 2).mul_const (t ^ 2)
  have hn := ((hasDerivAt_const c (1 : ℝ)).fun_sub hz).const_mul (t ^ 2)
  have hd := ((hasDerivAt_const c (1 : ℝ)).fun_add hz).fun_pow 2
  convert hn.fun_div hd (by positivity : (1 + c ^ 2 * t ^ 2) ^ 2 ≠ 0) using 1
  · ext x; rfl
  · unfold profileFactor2
    norm_num
    field_simp
    ring

theorem profile_rational_bound (d c t : ℝ) (hd : 0 < d) (hdc : d ≤ c) :
    t ^ 2 / (1 + c ^ 2 * t ^ 2) ≤ 1 / d ^ 2 := by
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hd)).2
  have hc := sq_le_sq₀ hd.le (hd.le.trans hdc) |>.2 hdc
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  nlinarith

theorem profileFactor0_bound (d c t : ℝ) (hd : 0 < d) (hdc : d ≤ c) :
    |profileFactor0 c t| ≤ c / d ^ 2 := by
  have hc : 0 ≤ c := hd.le.trans hdc
  have hf : 0 ≤ profileFactor0 c t := by unfold profileFactor0; positivity
  rw [abs_of_nonneg hf]
  have hh := mul_le_mul_of_nonneg_left (profile_rational_bound d c t hd hdc) hc
  simpa [profileFactor0, mul_div_assoc, div_eq_mul_inv, mul_assoc] using hh

theorem profileFactor1_bound (d c t : ℝ) (hd : 0 < d) (hdc : d ≤ c) :
    |profileFactor1 c t| ≤ 1 / d ^ 2 := by
  have hz : 0 ≤ c ^ 2 * t ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg t)
  have ha : |1 - c ^ 2 * t ^ 2| ≤ 1 + c ^ 2 * t ^ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |profileFactor1 c t| = t ^ 2 * |1 - c ^ 2 * t ^ 2| / (1 + c ^ 2 * t ^ 2) ^ 2 := by
      simp [profileFactor1, abs_mul, abs_div, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (by positivity : 0 < 1 + c ^ 2 * t ^ 2)]
    _ ≤ t ^ 2 * (1 + c ^ 2 * t ^ 2) / (1 + c ^ 2 * t ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg t)) (by positivity)
    _ = t ^ 2 / (1 + c ^ 2 * t ^ 2) := by field_simp
    _ ≤ _ := profile_rational_bound d c t hd hdc

theorem profileFactor2_bound (d c U t : ℝ) (hd : 0 < d) (hdc : d ≤ c) (hcU : c ≤ U) :
    |profileFactor2 c t| ≤ 6 * U / d ^ 4 := by
  have hc : 0 < c := hd.trans_le hdc
  have hz : 0 ≤ c ^ 2 * t ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg t)
  have hD : 0 < 1 + c ^ 2 * t ^ 2 := by positivity
  have ha : |3 - c ^ 2 * t ^ 2| ≤ 3 * (1 + c ^ 2 * t ^ 2) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hratio : |3 - c ^ 2 * t ^ 2| / (1 + c ^ 2 * t ^ 2) ≤ 3 :=
    (div_le_iff₀ hD).2 ha
  have hr := profile_rational_bound d c t hd hdc
  have hr2 : (t ^ 2 / (1 + c ^ 2 * t ^ 2)) ^ 2 ≤ (1 / d ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr 2
  have he : |profileFactor2 c t| =
      (2 * c) * (t ^ 2 / (1 + c ^ 2 * t ^ 2)) ^ 2 *
        (|3 - c ^ 2 * t ^ 2| / (1 + c ^ 2 * t ^ 2)) := by
    unfold profileFactor2
    rw [abs_div, abs_mul, abs_mul, abs_mul]
    simp only [abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos hc, abs_of_nonneg (by positivity : 0 ≤ t ^ 4),
      abs_of_pos (pow_pos hD 3)]
    field_simp
  rw [he]
  calc
    _ ≤ (2 * c) * (1 / d ^ 2) ^ 2 * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by positivity)) hratio (by positivity) (by positivity)
    _ ≤ (2 * U) * (1 / d ^ 2) ^ 2 * 3 := by gcongr
    _ = 6 * U / d ^ 4 := by ring

#print axioms hasDerivAt_profileFactor0
#print axioms hasDerivAt_profileFactor1
#print axioms profileFactor2_bound

end SectionProof



