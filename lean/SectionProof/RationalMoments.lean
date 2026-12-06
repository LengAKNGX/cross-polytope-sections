module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

public section

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace SectionProof

/-- Domination by the Cauchy kernel: this discharges integrability explicitly. -/
theorem rational_moment_bound (x : ℝ) (k p : ℕ) (hp : k + 1 ≤ p) :
    x ^ (2 * k) / (1 + x ^ 2) ^ p ≤ (1 + x ^ 2)⁻¹ := by
  have hs : 0 < 1 + x ^ 2 := by positivity
  have hs1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hn : x ^ (2 * k) ≤ (1 + x ^ 2) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg x) (by linarith) k
  have hmul : x ^ (2 * k) * (1 + x ^ 2) ≤ (1 + x ^ 2) ^ (k + 1) := by
    calc
      _ ≤ (1 + x ^ 2) ^ k * (1 + x ^ 2) := mul_le_mul_of_nonneg_right hn hs.le
      _ = _ := (pow_succ _ _).symm
  have he : (1 + x ^ 2) ^ (k + 1) ≤ (1 + x ^ 2) ^ p :=
    pow_le_pow_right₀ hs1 hp
  rw [← one_div]
  apply (div_le_div_iff₀ (pow_pos hs p) hs).2
  simpa using hmul.trans he

theorem integrable_rational_moment (k p : ℕ) (hp : k + 1 ≤ p) :
    Integrable (fun x : ℝ => x ^ (2 * k) / (1 + x ^ 2) ^ p) := by
  have hc : Continuous (fun x : ℝ => x ^ (2 * k) / (1 + x ^ 2) ^ p) := by
    apply Continuous.div₀
    · fun_prop
    · fun_prop
    · intro x
      exact pow_ne_zero _ (ne_of_gt (by positivity : 0 < 1 + x ^ 2))
  apply integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have hn : 0 ≤ x ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) k
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (by positivity))]
  exact rational_moment_bound x k p hp

#print axioms rational_moment_bound
#print axioms integrable_rational_moment




/-- Boundary control for the primitive used in the moment recurrence. -/
theorem moment_primitive_bound (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    x ^ 5 / (1 + x ^ 2) ^ (m + 3) ≤ 1 / x := by
  have hxpos : 0 < x := by linarith
  have hs : 0 < 1 + x ^ 2 := by positivity
  have hbase : x ^ 6 ≤ (1 + x ^ 2) ^ 3 := by
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have he : (1 + x ^ 2) ^ 3 ≤ (1 + x ^ 2) ^ (m + 3) :=
    pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) (by omega)
  apply (div_le_div_iff₀ (pow_pos hs _) hxpos).2
  nlinarith [hbase.trans he]

theorem moment_primitive_tendsto (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ 5 / (1 + x ^ 2) ^ (m + 3)) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun x : ℝ => 1 / x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact moment_primitive_bound m x hx
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem hasDerivAt_moment_primitive (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 5 / (1 + y ^ 2) ^ (m + 3))
      (5 * (x ^ 4 / (1 + x ^ 2) ^ (m + 4)) -
        (2 * (m : ℝ) + 1) * (x ^ 6 / (1 + x ^ 2) ^ (m + 4))) x := by
  have hs : 0 < 1 + x ^ 2 := by positivity
  have hnum : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := by
    convert (hasDerivAt_id x).fun_pow 5 using 1 <;> norm_num
  have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2) using 1 <;>
      norm_num
  convert hnum.fun_div (hsq.fun_pow (m + 3)) (pow_ne_zero _ hs.ne') using 1
  simp only [Nat.cast_add, Nat.cast_ofNat, show m + 3 - 1 = m + 2 by omega]
  field_simp
  simp only [pow_add]
  ring

/-- An actual improper-integral identity, with integrability and limits proved. -/
theorem rational_moment_recurrence (m : ℕ) :
    (2 * (m : ℝ) + 1) *
        (∫ x in Ioi (0 : ℝ), x ^ 6 / (1 + x ^ 2) ^ (m + 4)) =
      5 * (∫ x in Ioi (0 : ℝ), x ^ 4 / (1 + x ^ 2) ^ (m + 4)) := by
  have h4 : IntegrableOn (fun x : ℝ => x ^ 4 / (1 + x ^ 2) ^ (m + 4)) (Ioi 0) := by
    exact (integrable_rational_moment 2 (m + 4) (by omega)).integrableOn
  have h6 : IntegrableOn (fun x : ℝ => x ^ 6 / (1 + x ^ 2) ^ (m + 4)) (Ioi 0) := by
    exact (integrable_rational_moment 3 (m + 4) (by omega)).integrableOn
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_hx : x ∈ Ici (0 : ℝ)) => hasDerivAt_moment_primitive m x)
    ((h4.const_mul 5).sub (h6.const_mul (2 * (m : ℝ) + 1)))
    (moment_primitive_tendsto m)
  simp only [zero_pow (by omega : 5 ≠ 0), zero_div, sub_zero] at hi
  rw [integral_sub (h4.const_mul 5) (h6.const_mul (2 * (m : ℝ) + 1)),
    integral_const_mul, integral_const_mul] at hi
  linarith

#print axioms moment_primitive_bound
#print axioms moment_primitive_tendsto
#print axioms hasDerivAt_moment_primitive
#print axioms rational_moment_recurrence


/-- The normalizing integral is genuinely positive, not Lean's default integral value. -/
theorem rational_moment4_pos (m : ℕ) :
    0 < ∫ x in Ioi (0 : ℝ), x ^ 4 / (1 + x ^ 2) ^ (m + 4) := by
  let f := fun x : ℝ => x ^ 4 / (1 + x ^ 2) ^ (m + 4)
  have hi : Integrable f (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_rational_moment 2 (m + 4) (by omega)).integrableOn
  have hnon : ∀ x, 0 ≤ f x := fun x => by dsimp [f]; positivity
  change 0 < ∫ x, f x ∂(volume.restrict (Ioi (0 : ℝ)))
  apply (integral_pos_iff_support_of_nonneg hnon hi).2
  have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support f := by
    intro x hx
    change f x ≠ 0
    apply ne_of_gt
    dsimp [f]
    apply div_pos
    · exact pow_pos (by linarith [hx.1]) _
    · positivity
  have hm : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo 1 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have he : Ioo (1 : ℝ) 2 ∩ Ioi 0 = Ioo 1 2 := by
      apply inter_eq_left.mpr
      intro x hx
      exact lt_trans (by norm_num : (0 : ℝ) < 1) hx.1
    rw [he, Real.volume_Ioo]
    norm_num
  exact lt_of_lt_of_le hm (measure_mono hsub)

/-- Exact second moment of the normalized rational density on the half-line. -/
theorem rational_second_moment (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ 6 / (1 + x ^ 2) ^ (m + 4)) /
        (∫ x in Ioi (0 : ℝ), x ^ 4 / (1 + x ^ 2) ^ (m + 4)) =
      5 / (2 * (m : ℝ) + 1) := by
  have hp := rational_moment4_pos m
  have hc : 0 < 2 * (m : ℝ) + 1 := by positivity
  apply (div_eq_div_iff hp.ne' hc.ne').2
  nlinarith [rational_moment_recurrence m]

/-- Positivity of the signed kernel used to prove strict concavity. -/
theorem concavity_base_kernel_pos :
    0 < ∫ x in Ioi (0 : ℝ), x ^ 4 * (3 - x ^ 2) / (1 + x ^ 2) ^ 5 := by
  have h4 := (integrable_rational_moment 2 5 (by omega)).integrableOn (s := Ioi (0 : ℝ))
  have h6 := (integrable_rational_moment 3 5 (by omega)).integrableOn (s := Ioi (0 : ℝ))
  have he : (fun x : ℝ => x ^ 4 * (3 - x ^ 2) / (1 + x ^ 2) ^ 5) =
      (fun x : ℝ => 3 * (x ^ 4 / (1 + x ^ 2) ^ 5) - x ^ 6 / (1 + x ^ 2) ^ 5) := by
    funext x
    ring
  rw [he, integral_sub (h4.const_mul 3) h6, integral_const_mul]
  have hp := rational_moment4_pos 1
  have hr := rational_moment_recurrence 1
  norm_num at hp hr
  linarith

#print axioms rational_moment4_pos
#print axioms rational_second_moment
#print axioms concavity_base_kernel_pos

end SectionProof


