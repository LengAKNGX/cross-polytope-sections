module

public import SectionProof.ProfileFactors

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def profileIntegrand0 {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) : ℝ :=
  profileFactor0 c t * sectionKernel a t
noncomputable def profileIntegrand1 {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) : ℝ :=
  profileFactor1 c t * sectionKernel a t
noncomputable def profileIntegrand2 {n : ℕ} (a : Fin n → ℝ) (c t : ℝ) : ℝ :=
  profileFactor2 c t * sectionKernel a t

noncomputable def profileDerivative {n : ℕ} (a : Fin n → ℝ) (c : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), profileIntegrand1 a c t) - sectionIntegral a / 2

theorem continuous_profileIntegrand0 {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Continuous (profileIntegrand0 a c) := by
  apply Continuous.mul ?_ (continuous_sectionKernel a)
  unfold profileFactor0
  fun_prop (disch := intros; positivity)

theorem continuous_profileIntegrand1 {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Continuous (profileIntegrand1 a c) := by
  apply Continuous.mul ?_ (continuous_sectionKernel a)
  unfold profileFactor1
  fun_prop (disch := intros; positivity)

theorem continuous_profileIntegrand2 {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    Continuous (profileIntegrand2 a c) := by
  apply Continuous.mul ?_ (continuous_sectionKernel a)
  unfold profileFactor2
  fun_prop (disch := intros; positivity)

theorem integrable_profileIntegrand0 {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) : Integrable (profileIntegrand0 a c) := by
  apply ((integrable_sectionKernel a ha).const_mul (c / c ^ 2)).mono'
    (continuous_profileIntegrand0 a c).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, profileIntegrand0, abs_mul, abs_of_pos (sectionKernel_pos a t)]
  exact mul_le_mul_of_nonneg_right (profileFactor0_bound c c t hc le_rfl)
    (sectionKernel_pos a t).le

theorem integrable_profileIntegrand1 {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) : Integrable (profileIntegrand1 a c) := by
  apply ((integrable_sectionKernel a ha).const_mul (1 / c ^ 2)).mono'
    (continuous_profileIntegrand1 a c).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, profileIntegrand1, abs_mul, abs_of_pos (sectionKernel_pos a t)]
  exact mul_le_mul_of_nonneg_right (profileFactor1_bound c c t hc le_rfl)
    (sectionKernel_pos a t).le

theorem integrable_profileIntegrand2 {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) : Integrable (profileIntegrand2 a c) := by
  apply ((integrable_sectionKernel a ha).const_mul (6 * c / c ^ 4)).mono'
    (continuous_profileIntegrand2 a c).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, profileIntegrand2, abs_mul, abs_of_pos (sectionKernel_pos a t)]
  exact mul_le_mul_of_nonneg_right (profileFactor2_bound c c c t hc le_rfl le_rfl)
    (sectionKernel_pos a t).le

theorem stationaryProfile_integral_repr {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    stationaryProfile a c = (∫ t in Ioi (0 : ℝ), profileIntegrand0 a c t) -
      c * (sectionIntegral a / 2) := by
  have he : (fun t => profileIntegrand0 a c t) =
      (fun t => c * (t ^ 2 * sectionKernel a t / (1 + c ^ 2 * t ^ 2))) := by
    ext t
    unfold profileIntegrand0 profileFactor0
    ring
  rw [he, integral_const_mul]
  unfold stationaryProfile
  ring

theorem hasDerivAt_profileIntegral0 {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun x => ∫ t in Ioi (0 : ℝ), profileIntegrand0 a x t)
      (∫ t in Ioi (0 : ℝ), profileIntegrand1 a c t) c := by
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := profileIntegrand0 a)
    (F' := profileIntegrand1 a) (bound := fun t => (1 / (c / 2) ^ 2) * sectionKernel a t)
    (s := Ioo (c / 2) (c + 1))
    (Ioo_mem_nhds (by linarith : c / 2 < c) (by linarith : c < c + 1))
    (Filter.Eventually.of_forall (fun x => (continuous_profileIntegrand0 a x).aestronglyMeasurable))
    (integrable_profileIntegrand0 a ha c hc).integrableOn
    (continuous_profileIntegrand1 a c).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => ?_))
    ((integrable_sectionKernel a ha).integrableOn.const_mul _)
    (Filter.Eventually.of_forall (fun t => ?_))
  · exact hh.2
  · intro x hx
    rw [Real.norm_eq_abs, profileIntegrand1, abs_mul, abs_of_pos (sectionKernel_pos a t)]
    exact mul_le_mul_of_nonneg_right (profileFactor1_bound (c / 2) x t
      (by linarith) hx.1.le) (sectionKernel_pos a t).le
  · intro x hx
    exact (hasDerivAt_profileFactor0 x t).mul_const (sectionKernel a t)

theorem hasDerivAt_profileIntegral1 {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun x => ∫ t in Ioi (0 : ℝ), profileIntegrand1 a x t)
      (∫ t in Ioi (0 : ℝ), profileIntegrand2 a c t) c := by
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := profileIntegrand1 a)
    (F' := profileIntegrand2 a) (bound := fun t => (6 * (c + 1) / (c / 2) ^ 4) * sectionKernel a t)
    (s := Ioo (c / 2) (c + 1))
    (Ioo_mem_nhds (by linarith : c / 2 < c) (by linarith : c < c + 1))
    (Filter.Eventually.of_forall (fun x => (continuous_profileIntegrand1 a x).aestronglyMeasurable))
    (integrable_profileIntegrand1 a ha c hc).integrableOn
    (continuous_profileIntegrand2 a c).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => ?_))
    ((integrable_sectionKernel a ha).integrableOn.const_mul _)
    (Filter.Eventually.of_forall (fun t => ?_))
  · exact hh.2
  · intro x hx
    rw [Real.norm_eq_abs, profileIntegrand2, abs_mul, abs_of_pos (sectionKernel_pos a t)]
    exact mul_le_mul_of_nonneg_right (profileFactor2_bound (c / 2) x (c + 1) t
      (by linarith) hx.1.le hx.2.le) (sectionKernel_pos a t).le
  · intro x hx
    exact (hasDerivAt_profileFactor1 x t).mul_const (sectionKernel a t)

theorem hasDerivAt_stationaryProfile {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) : HasDerivAt (stationaryProfile a) (profileDerivative a c) c := by
  have he : stationaryProfile a = fun x =>
      (∫ t in Ioi (0 : ℝ), profileIntegrand0 a x t) - x * (sectionIntegral a / 2) :=
    funext (stationaryProfile_integral_repr a)
  rw [he]
  convert (hasDerivAt_profileIntegral0 a ha c hc).fun_sub
    ((hasDerivAt_id c).mul_const (sectionIntegral a / 2)) using 1 <;> simp [profileDerivative]

theorem hasDerivAt_profileDerivative {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (c : ℝ) (hc : 0 < c) :
    HasDerivAt (profileDerivative a) (∫ t in Ioi (0 : ℝ), profileIntegrand2 a c t) c := by
  unfold profileDerivative
  simpa only [sub_zero] using (hasDerivAt_profileIntegral1 a ha c hc).fun_sub
    (hasDerivAt_const c (sectionIntegral a / 2))

#print axioms hasDerivAt_stationaryProfile
#print axioms hasDerivAt_profileDerivative

end SectionProof


