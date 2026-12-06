module

public import SectionProof.ProfileConcavity

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace SectionProof

theorem reciprocal_quadratic_lower (D E : ℝ) (hD : 0 < D) (hE : 0 < E) :
    1 - (E - D) / D ≤ D / E := by
  calc
    _ = (2 * D - E) / D := by field_simp; ring
    _ ≤ _ := (div_le_div_iff₀ hD hE).2 (by nlinarith [sq_nonneg (E - D)])

/-- A quadratic lower bound along the normalized pair perturbation forces h'(s)>=0. -/
theorem normalized_pair_scalar_necessary (J A B : ℝ)
    (hmax : ∀ e : ℝ, 0 < e → Real.sqrt (1 + 2 * e ^ 2) *
      (J - 2 * e ^ 2 * A - e ^ 4 * B) ≤ J) : J ≤ 2 * A := by
  have hbound (e : ℝ) (he : 0 < e) :
      2 * J / (Real.sqrt (1 + 2 * e ^ 2) + 1) ≤
        Real.sqrt (1 + 2 * e ^ 2) * (2 * A + e ^ 2 * B) := by
    let C := Real.sqrt (1 + 2 * e ^ 2)
    have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
    have hsq : C ^ 2 = 1 + 2 * e ^ 2 := Real.sq_sqrt (by positivity)
    have hratio : C - 1 = 2 * e ^ 2 / (C + 1) := by
      apply (eq_div_iff (by positivity : C + 1 ≠ 0)).2
      nlinarith
    have hid : C * (J - 2 * e ^ 2 * A - e ^ 4 * B) - J =
        e ^ 2 * (2 * J / (C + 1) - C * (2 * A + e ^ 2 * B)) := by
      calc
        _ = (C - 1) * J - C * e ^ 2 * (2 * A + e ^ 2 * B) := by ring
        _ = _ := by rw [hratio]; ring
    have hh := sub_nonpos.mpr (hmax e he)
    change C * (J - 2 * e ^ 2 * A - e ^ 4 * B) - J ≤ 0 at hh
    rw [hid] at hh
    have hh2 : 2 * J / (C + 1) - C * (2 * A + e ^ 2 * B) ≤ 0 := by
      exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using hh) (sq_pos_of_pos he)
    exact sub_nonpos.mp hh2
  have hL : ContinuousAt (fun e : ℝ => 2 * J / (Real.sqrt (1 + 2 * e ^ 2) + 1)) 0 := by
    fun_prop (disch := intros; positivity)
  have hR : ContinuousAt (fun e : ℝ => Real.sqrt (1 + 2 * e ^ 2) * (2 * A + e ^ 2 * B)) 0 := by
    fun_prop
  have hh := le_of_tendsto_of_tendsto (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.Eventually.mono (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) (fun e he => hbound e he))
  norm_num at hh
  linarith

#print axioms normalized_pair_scalar_necessary

end SectionProof


