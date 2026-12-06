module

public import SectionProof.FirstReduction
public import Mathlib.Topology.Order.Compact

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators

namespace SectionProof

theorem one_add_sum_le_product {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have hi := mul_le_mul_of_nonneg_left (ih hxs) (by linarith : 0 ≤ 1 + x a)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg hxa hs]

/-- A single Cauchy density dominates every admissible section integrand. -/
theorem sectionKernel_uniform_bound {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a) (t : ℝ) :
    sectionKernel a t ≤ (1 + t ^ 2)⁻¹ := by
  have hh := one_add_sum_le_product Finset.univ (fun i => (a i) ^ 2 * t ^ 2)
    (fun i _ => mul_nonneg (sq_nonneg (a i)) (sq_nonneg t))
  rw [← Finset.sum_mul, ha.2, one_mul] at hh
  unfold sectionKernel
  rw [Finset.prod_inv_distrib]
  apply (inv_le_inv₀ (Finset.prod_pos (fun i _ => by positivity)) (by positivity)).2
  exact hh

theorem continuousOn_sectionIntegral (n : ℕ) :
    ContinuousOn (fun a : Fin n → ℝ => sectionIntegral a) {a | Admissible a} := by
  apply continuousOn_of_dominated
    (bound := fun t : ℝ => (1 + t ^ 2)⁻¹)
  · intro a ha
    exact (continuous_sectionKernel a).aestronglyMeasurable
  · intro a ha
    apply Filter.Eventually.of_forall
    intro t
    change ‖sectionKernel a t‖ ≤ (1 + t ^ 2)⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (sectionKernel_pos a t).le]
    exact sectionKernel_uniform_bound a ha t
  · exact integrable_inv_one_add_sq.integrableOn
  · apply Filter.Eventually.of_forall
    intro t
    apply Continuous.continuousOn
    fun_prop (disch := intros; positivity)

theorem isClosed_admissible (n : ℕ) : IsClosed {a : Fin n → ℝ | Admissible a} := by
  change IsClosed ({a : Fin n → ℝ | (∑ i, a i) = 0} ∩
    {a : Fin n → ℝ | (∑ i, (a i) ^ 2) = 1})
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_admissible (n : ℕ) : IsCompact {a : Fin n → ℝ | Admissible a} := by
  apply (isCompact_Icc (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_admissible n)
  intro a ha
  have hs : ∀ i, (a i) ^ 2 ≤ 1 := by
    intro i
    have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (a j))
      (Finset.mem_univ i)
    rwa [ha.2] at hh
  exact ⟨fun i => by nlinarith [hs i], fun i => by nlinarith [hs i]⟩

theorem admissible_nonempty (n : ℕ) (hn : 2 ≤ n) :
    Set.Nonempty {a : Fin n → ℝ | Admissible a} := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have hh := congrArg Fin.val h; simp [i, j] at hh
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨signedPair i j c, signedPair_sum i j c, ?_⟩
  change squaredNorm (signedPair i j c) = 1
  rw [signedPair_norm i j hij, hc]
  norm_num

/-- A global maximizer actually exists; the structure theorem is not vacuous. -/
theorem exists_sectionIntegral_maximizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : Fin n → ℝ, Admissible a ∧
      ∀ b : Fin n → ℝ, Admissible b → sectionIntegral b ≤ sectionIntegral a := by
  exact (isCompact_admissible n).exists_isMaxOn (admissible_nonempty n hn)
    (continuousOn_sectionIntegral n)

#print axioms sectionKernel_uniform_bound
#print axioms continuousOn_sectionIntegral
#print axioms exists_sectionIntegral_maximizer

end SectionProof

