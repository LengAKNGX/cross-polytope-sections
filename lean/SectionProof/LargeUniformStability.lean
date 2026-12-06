module

public import SectionProof.UniformScalarDensity
public import SectionProof.FiniteUniformStability

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

theorem scalar_derivative_rate_algebra (m : ℕ) (hm : 9 ≤ m) (tau : ℝ)
    (htau : 1 ≤ tau) (htauM : tau ≤ m) :
    Real.exp (-1) / 12800 *
        (2 * ((m : ℝ) + 2) * (tau + (m : ℝ)) * (tau - 1) / (scalarDenominator m tau) ^ 2) ≤
      (scalarPrefactor m tau / Real.sqrt (scalarDenominator m tau)) *
        (((m : ℝ) - 1) / 20) * (Real.exp (-1) / 80 / (tau + (m : ℝ)) ^ 5) := by
  let b := tau + (m : ℝ)
  let D := scalarDenominator m tau
  have hmr : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := by dsimp [b]; linarith
  have hD : 0 < D := scalarDenominator_pos m (by omega) tau
  have hS : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hDb : b ^ 2 ≤ D := by dsimp [D,scalarDenominator,b]; nlinarith [sq_nonneg tau]
  have hSsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
  have hSb : b ≤ Real.sqrt D := by nlinarith
  have hR : b / D ≤ 1 / Real.sqrt D := by
    apply (div_le_div_iff₀ hD hS).2
    nlinarith [mul_le_mul_of_nonneg_right hSb hS.le]
  have hP : 2 * (m : ℝ) * b ^ 2 * (tau - 1) ≤ scalarPrefactor m tau := by
    have hprod := mul_le_mul (show b ≤ 2 * tau + (m : ℝ) by dsimp [b]; linarith)
      (show b ≤ b + 1 by linarith) hb.le (by linarith)
    have hh := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 2 * (m : ℝ) * (tau - 1) by positivity)
    dsimp [scalarPrefactor,b] at *
    nlinarith
  have hP0 : 0 ≤ scalarPrefactor m tau := by
    unfold scalarPrefactor
    positivity
  have hPR : (2 * (m : ℝ) * b ^ 2 * (tau - 1)) * (b / D) ≤
      scalarPrefactor m tau / Real.sqrt D := by
    have hh := mul_le_mul hP hR (by positivity) hP0
    simpa only [div_eq_mul_inv,one_mul] using hh
  have hgap : (m : ℝ) / 40 ≤ ((m : ℝ) - 1) / 20 := by linarith
  have hprod := mul_le_mul hPR hgap (by positivity : (0 : ℝ) ≤ (m : ℝ) / 40)
    (div_nonneg hP0 hS.le)
  have hprod2 := mul_le_mul_of_nonneg_right hprod
    (show 0 ≤ Real.exp (-1) / 80 / b ^ 5 by positivity)
  have hlow : Real.exp (-1) * (m : ℝ) ^ 2 * (tau - 1) / (1600 * D * b ^ 2) ≤
      scalarPrefactor m tau / Real.sqrt D * (((m : ℝ) - 1) / 20) *
        (Real.exp (-1) / 80 / b ^ 5) := by
    convert hprod2 using 1 <;> field_simp <;> ring
  have hmb : ((m : ℝ) + 2) * b ≤ 4 * (m : ℝ) ^ 2 := by
    have hh := mul_le_mul (show (m : ℝ) + 2 ≤ 2 * m by linarith)
      (show b ≤ 2 * (m : ℝ) by dsimp [b]; linarith) hb.le (by linarith)
    nlinarith
  have hDD : D * b ^ 2 ≤ D ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hDb hD.le]
  have hbase : (((m : ℝ) + 2) * b) / D ^ 2 ≤
      (4 * (m : ℝ) ^ 2) / (D * b ^ 2) := by
    calc
      _ ≤ (4 * (m : ℝ) ^ 2) / D ^ 2 := div_le_div_of_nonneg_right hmb (sq_nonneg D)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hD) (mul_pos hD (sq_pos_of_pos hb))).2
        exact mul_le_mul_of_nonneg_left hDD (by positivity)
  have hbase2 := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ Real.exp (-1) * (tau - 1) / 6400 by positivity)
  have hfinish : Real.exp (-1) / 12800 *
      (2 * ((m : ℝ) + 2) * b * (tau - 1) / D ^ 2) ≤
        Real.exp (-1) * (m : ℝ) ^ 2 * (tau - 1) / (1600 * D * b ^ 2) := by
    convert hbase2 using 1 <;> field_simp <;> ring
  exact hfinish.trans hlow

theorem scalar_derivative_quantitative (m : ℕ) (hm : 9 ≤ m) (tau : ℝ)
    (htau : 1 ≤ tau) (htauM : tau ≤ m) :
    Real.exp (-1) / 12800 * deriv (scalarShapeError m) tau ≤
      -deriv (scalarSectionIntegral m) tau := by
  have hm1 : 1 ≤ m := by omega
  have hP0 : 0 ≤ scalarPrefactor m tau := by
    unfold scalarPrefactor
    have hm0 := Nat.cast_nonneg (α := ℝ) m
    positivity
  have hroot : 0 < Real.sqrt (scalarDenominator m tau) :=
    Real.sqrt_pos.2 (scalarDenominator_pos m hm1 tau)
  have hr := scalar_derivative_rate_algebra m hm tau htau htauM
  rw [(hasDerivAt_scalarShapeError m hm1 tau).deriv,
    (hasDerivAt_scalarSectionIntegral_factored m hm1 tau htau).deriv]
  apply hr.trans
  have h0 := integral_derivativeDensity_uniform_lower m hm1 tau htau
  have hT := quantitative_target_integral_bound m hm tau htau
  have hmr : (9 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ (scalarPrefactor m tau / Real.sqrt (scalarDenominator m tau)) *
        (((m : ℝ) - 1) / 20) *
        (∫ t in Ioi (0 : ℝ), derivativeDensity m (tau + (m : ℝ)) tau t) :=
      mul_le_mul_of_nonneg_left h0 (mul_nonneg (div_nonneg hP0 hroot.le) (by linarith))
    _ = (scalarPrefactor m tau / Real.sqrt (scalarDenominator m tau)) *
        ((((m : ℝ) - 1) / 20) *
        (∫ t in Ioi (0 : ℝ), derivativeDensity m (tau + (m : ℝ)) tau t)) := by ring
    _ ≤ (scalarPrefactor m tau / Real.sqrt (scalarDenominator m tau)) *
        (-(∫ t in Ioi (0 : ℝ), scalarTargetIntegrand m tau t)) :=
      mul_le_mul_of_nonneg_left hT (div_nonneg hP0 hroot.le)
    _ = _ := by ring

theorem scalar_local_uniform_shape_gap (m : ℕ) (hm : 9 ≤ m) (tau : ℝ)
    (htau : 1 ≤ tau) (htauM : tau ≤ m) :
    Real.exp (-1) / 12800 * scalarShapeError m tau ≤
      scalarSectionIntegral m 1 - scalarSectionIntegral m tau := by
  have hm1 : 1 ≤ m := by omega
  let F := fun s : ℝ => scalarSectionIntegral m s + Real.exp (-1) / 12800 * scalarShapeError m s
  have hdiff (s : ℝ) (hs : 1 ≤ s) := (hasDerivAt_scalarSectionIntegral_factored m hm1 s hs).add
    ((hasDerivAt_scalarShapeError m hm1 s).const_mul (Real.exp (-1) / 12800))
  have hanti : AntitoneOn F (Icc 1 (m : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 (m : ℝ))
    · intro s hs
      exact (hdiff s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hdiff s hs.1.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      change deriv (scalarSectionIntegral m + fun y => Real.exp (-1) / 12800 * scalarShapeError m y) s ≤ 0
      rw [(hdiff s hs.1.le).deriv]
      have hh := scalar_derivative_quantitative m hm s hs.1.le hs.2.le
      rw [(hasDerivAt_scalarShapeError m hm1 s).deriv,
        (hasDerivAt_scalarSectionIntegral_factored m hm1 s hs.1.le).deriv] at hh
      linarith
  have hh := hanti (show (1 : ℝ) ∈ Icc 1 (m : ℝ) by
    have hmr : (9 : ℝ) ≤ m := by exact_mod_cast hm
    constructor <;> linarith) ⟨htau,htauM⟩ htau
  dsimp [F] at hh
  rw [scalarShapeError_one] at hh
  linarith

theorem scalar_large_uniform_shape_gap (m : ℕ) (hm : 9 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    Real.exp (-1) / 128000 * scalarShapeError m tau ≤
      scalarSectionIntegral m 1 - scalarSectionIntegral m tau := by
  have hm1 : 1 ≤ m := by omega
  have hmr : (9 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases htauM : tau ≤ m
  · have hh := scalar_local_uniform_shape_gap m hm tau htau htauM
    have hge := scalarShapeError_nonneg m hm1 tau
    nlinarith [mul_nonneg (Real.exp_pos (-1)).le hge]
  · have hlocal := scalar_local_uniform_shape_gap m hm m (by linarith) (by rfl)
    have hgeom := scalarShapeError_at_m m hm
    have hbound := scalarShapeError_le_one m hm1 tau htau
    have hanti := (strictAntiOn_scalarSectionIntegral_large m hm).antitoneOn
      (show (m : ℝ) ∈ Ici (1 : ℝ) by change (1 : ℝ) ≤ m; linarith) htau (le_of_not_ge htauM)
    have hm1low := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ Real.exp (-1) / 12800 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hbound (show 0 ≤ Real.exp (-1) / 128000 by positivity)
    linarith

theorem scalar_all_uniform_shape_gap (m : ℕ) (hm : 4 ≤ m) (tau : ℝ) (htau : 1 ≤ tau) :
    Real.exp (-1) / 128000 * scalarShapeError m tau ≤
      scalarSectionIntegral m 1 - scalarSectionIntegral m tau := by
  by_cases hlarge : 9 ≤ m
  · exact scalar_large_uniform_shape_gap m hlarge tau htau
  · have hh := finite_uniform_shape_gap m hm (by omega) tau htau
    have hc : Real.exp (-1) / 128000 ≤ Real.pi / 512 := by
      have he := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)
      have hp := Real.pi_gt_three
      linarith
    exact (mul_le_mul_of_nonneg_right hc (scalarShapeError_nonneg m (by omega) tau)).trans hh

#print axioms scalar_derivative_quantitative
#print axioms scalar_all_uniform_shape_gap

end SectionProof
