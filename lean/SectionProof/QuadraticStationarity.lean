module

public import SectionProof.StrictGradientSupport
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

noncomputable def diagonalForm {n : ℕ} (w b : Fin n → ℝ) : ℝ := ∑ i, w i * (b i) ^ 2
noncomputable def squaredNorm {n : ℕ} (b : Fin n → ℝ) : ℝ := ∑ i, (b i) ^ 2

theorem homogeneous_quadratic_bound {n : ℕ} (w : Fin n → ℝ) (L : ℝ)
    (hbound : ∀ b : Fin n → ℝ, Admissible b → diagonalForm w b ≤ L)
    (b : Fin n → ℝ) (hz : (∑ i, b i) = 0) :
    diagonalForm w b ≤ L * squaredNorm b := by
  classical
  have hn : 0 ≤ squaredNorm b := Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  by_cases hzero : squaredNorm b = 0
  · have hbzero : ∀ i, b i = 0 := by
      intro i
      have hi : (b i) ^ 2 ≤ squaredNorm b :=
        Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
      rw [hzero] at hi
      nlinarith [sq_nonneg (b i)]
    simp [diagonalForm, squaredNorm, hbzero]
  · have hpos : 0 < squaredNorm b := lt_of_le_of_ne hn (Ne.symm hzero)
    have hsq : (Real.sqrt (squaredNorm b)) ^ 2 = squaredNorm b := Real.sq_sqrt hn
    have hb : Admissible (fun i => b i / Real.sqrt (squaredNorm b)) := by
      constructor
      · change (∑ i, b i / Real.sqrt (squaredNorm b)) = 0
        rw [← Finset.sum_div, hz, zero_div]
      · simp_rw [div_pow]
        rw [← Finset.sum_div, hsq]
        exact div_self hzero
    have hh := hbound _ hb
    change (∑ i, w i * (b i / Real.sqrt (squaredNorm b)) ^ 2) ≤ L at hh
    simp_rw [div_pow, ← mul_div_assoc] at hh
    rw [← Finset.sum_div, hsq] at hh
    exact (div_le_iff₀ hpos).1 hh

theorem quadratic_linear_term_zero (T B : ℝ)
    (h : ∀ t : ℝ, 2 * t * T + t ^ 2 * B ≤ 0) : T = 0 := by
  have hm : IsLocalMax (fun t : ℝ => 2 * t * T + t ^ 2 * B) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using h t
  have hd : HasDerivAt (fun t : ℝ => 2 * t * T + t ^ 2 * B) (2 * T) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * T)).add
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const B)) using 1
    · ext t; simp; ring
    · simp
  have hh := hm.hasDerivAt_eq_zero hd
  linarith

/-- The top Rayleigh vector satisfies stationarity, proved by unrestricted zero-sum perturbations. -/
theorem quadratic_stationarity {n : ℕ} (w a : Fin n → ℝ) (ha : Admissible a)
    (hbound : ∀ b : Fin n → ℝ, Admissible b → diagonalForm w b ≤ diagonalForm w a) :
    ∀ i j, (w i - diagonalForm w a) * a i = (w j - diagonalForm w a) * a j := by
  classical
  let L := diagonalForm w a
  have hpert (d : Fin n → ℝ) (hz : (∑ i, d i) = 0) :
      (∑ i, (w i - L) * a i * d i) = 0 := by
    apply quadratic_linear_term_zero _ (∑ i, (w i - L) * (d i) ^ 2)
    intro t
    have hzb : (∑ i, (a i + t * d i)) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha.1, hz]
      ring
    have hh := homogeneous_quadratic_bound w L hbound (fun i => a i + t * d i) hzb
    have hexp : diagonalForm w (fun i => a i + t * d i) -
        L * squaredNorm (fun i => a i + t * d i) =
        2 * t * (∑ i, (w i - L) * a i * d i) +
        t ^ 2 * (∑ i, (w i - L) * (d i) ^ 2) := by
      have hbase : (∑ i, (w i - L) * (a i) ^ 2) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [ha.2]
        change L - L * 1 = 0
        ring
      have hid : ∀ i, w i * (a i + t * d i) ^ 2 - L * (a i + t * d i) ^ 2 =
          (w i - L) * (a i) ^ 2 + 2 * t * ((w i - L) * a i * d i) +
            t ^ 2 * ((w i - L) * (d i) ^ 2) := by intro i; ring
      unfold diagonalForm squaredNorm
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hbase]
      ring
    linarith
  intro i j
  by_cases hij : i = j
  · simp [hij]
  · let d : Fin n → ℝ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hdz : (∑ k, d k) = 0 := by
      simp [d, Finset.sum_sub_distrib]
    have hh := hpert d hdz
    have heq : (∑ k, (w k - L) * a k * d k) =
        (w i - L) * a i - (w j - L) * a j := by
      simp [d, mul_sub, Finset.sum_sub_distrib]
    rw [heq] at hh
    exact sub_eq_zero.mp hh

theorem maximal_gradient_stationarity {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (hmax : ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a) :
    ∀ i j, (sectionGradient a i - diagonalForm (sectionGradient a) a) * a i =
      (sectionGradient a j - diagonalForm (sectionGradient a) a) * a j := by
  apply quadratic_stationarity _ a ha
  intro b hb
  exact maximal_gradient_quadratic_bound a ha hmax b hb

#print axioms homogeneous_quadratic_bound
#print axioms quadratic_stationarity
#print axioms maximal_gradient_stationarity

end SectionProof


