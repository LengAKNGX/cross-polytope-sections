module

public import SectionProof.QuantitativeSupport

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

/-- The compact closed fiber. Zero coordinates are allowed deliberately. -/
def fixedSignFiber {n : ℕ} (k : Fin n) (c : ℝ) : Set (Fin n → ℝ) :=
  {a | Admissible a ∧ a k = c ∧ ∀ i, i ≠ k → 0 ≤ a i}

theorem isClosed_fixedSignFiber {n : ℕ} (k : Fin n) (c : ℝ) :
    IsClosed (fixedSignFiber k c) := by
  have hp : IsClosed {a : Fin n → ℝ | ∀ i, i ≠ k → 0 ≤ a i} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro hik
    exact isClosed_le continuous_const (continuous_apply i)
  exact (isClosed_admissible n).inter
    ((isClosed_eq (continuous_apply k) continuous_const).inter hp)

theorem isCompact_fixedSignFiber {n : ℕ} (k : Fin n) (c : ℝ) :
    IsCompact (fixedSignFiber k c) :=
  (isCompact_admissible n).of_isClosed_subset (isClosed_fixedSignFiber k c)
    (fun _ h => h.1)

theorem exists_fixedSignFiber_maximizer {n : ℕ} (a : Fin n → ℝ)
    (ha : Admissible a) (k : Fin n) (hpos : ∀ i, i ≠ k → 0 ≤ a i) :
    ∃ b : Fin n → ℝ, b ∈ fixedSignFiber k (a k) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      ∀ x ∈ fixedSignFiber k (a k), sectionIntegral x ≤ sectionIntegral b := by
  have hmem : a ∈ fixedSignFiber k (a k) := ⟨ha,rfl,hpos⟩
  obtain ⟨b,hb,hm⟩ := (isCompact_fixedSignFiber k (a k)).exists_isMaxOn
    ⟨a,hmem⟩ ((continuousOn_sectionIntegral n).mono (fun _ h => h.1))
  exact ⟨b,hb,hm hmem,hm⟩

theorem fiber_maximizer_support_control {n : ℕ} (k : Fin n) (c : ℝ)
    (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (b : Fin n → ℝ) (hb : b ∈ fixedSignFiber k c) :
    diagonalForm (sectionGradient a) b +
        Real.exp (-1) / 120 * squaredCoefficientDistance a b ≤
      diagonalForm (sectionGradient a) a := by
  have hs := sectionIntegral_support_quadratic a b ha.1 hb.1
  have hm := hmax b hb
  linarith

theorem fiber_maximizer_quadratic_max {n : ℕ} (k : Fin n) (c : ℝ)
    (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (b : Fin n → ℝ) (hb : b ∈ fixedSignFiber k c) :
    diagonalForm (sectionGradient a) b ≤ diagonalForm (sectionGradient a) a := by
  have h := fiber_maximizer_support_control k c a ha hmax b hb
  have hd : 0 ≤ squaredCoefficientDistance a b :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp := mul_nonneg (show 0 ≤ Real.exp (-1) / 120 by positivity) hd
  linarith

theorem fiber_squares_determine_vector {n : ℕ} (k : Fin n) (c : ℝ)
    (a b : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c) (hb : b ∈ fixedSignFiber k c)
    (hsq : ∀ i, (a i) ^ 2 = (b i) ^ 2) : a = b := by
  funext i
  by_cases hik : i = k
  · subst i; exact ha.2.1.trans hb.2.1.symm
  · have hpa := ha.2.2 i hik
    have hpb := hb.2.2 i hik
    nlinarith [hsq i]

theorem fiber_coefficient_distance_pos {n : ℕ} (k : Fin n) (c : ℝ)
    (a b : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c) (hb : b ∈ fixedSignFiber k c)
    (hne : a ≠ b) : 0 < squaredCoefficientDistance a b := by
  have hnonneg : 0 ≤ squaredCoefficientDistance a b :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply lt_of_le_of_ne hnonneg
  intro heq
  have hd : squaredCoefficientDistance a b = 0 := heq.symm
  apply hne
  apply fiber_squares_determine_vector k c a b ha hb
  intro i
  have hi : ((b i) ^ 2 - (a i) ^ 2) ^ 2 ≤ squaredCoefficientDistance a b :=
    Finset.single_le_sum (fun j _ => sq_nonneg ((b j) ^ 2 - (a j) ^ 2)) (Finset.mem_univ i)
  rw [hd] at hi
  nlinarith [sq_nonneg ((b i) ^ 2 - (a i) ^ 2)]

/-- The fiber maximizer is a strict maximizer of its own quadratic support.
This does not assert uniqueness of the original integral maximizer. -/
theorem fiber_maximizer_strict_quadratic_max {n : ℕ} (k : Fin n) (c : ℝ)
    (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (b : Fin n → ℝ) (hb : b ∈ fixedSignFiber k c) (hne : a ≠ b) :
    diagonalForm (sectionGradient a) b < diagonalForm (sectionGradient a) a := by
  have h := fiber_maximizer_support_control k c a ha hmax b hb
  have hp := mul_pos (show 0 < Real.exp (-1) / 120 by positivity)
    (fiber_coefficient_distance_pos k c a b ha hb hne)
  linarith

#print axioms exists_fixedSignFiber_maximizer
#print axioms fiber_maximizer_strict_quadratic_max

end SectionProof
