module

public import SectionProof.FiberTwoValues
public import SectionProof.FiberTripleIntegral

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

/-- A repeated larger positive value admits a strictly improving feasible
triple variation. The proof uses kernel support, not an ambient Hessian. -/
theorem fiber_no_repeated_larger_positive {n : ℕ} (a : Fin n → ℝ) (k : Fin n)
    (ha : a ∈ fixedSignFiber k (a k)) (hak : a k < 0)
    (hpos : ∀ u, u ≠ k → 0 < a u)
    (hmax : ∀ b ∈ fixedSignFiber k (a k), sectionIntegral b ≤ sectionIntegral a)
    (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hik : i ≠ k) (hjk : j ≠ k) (hlk : l ≠ k)
    (s r : ℝ) (hr : 0 < r) (hrs : r < s)
    (hi : a i = s) (hj : a j = r) (hl : a l = s) : False := by
  let G := ∫ t in Ioi (0 : ℝ), tripleGainDensity a s r t
  let H := ∫ t in Ioi (0 : ℝ), tripleErrorDensity a s r t
  let P := fun e : ℝ => e ^ 2 * (s-r+e)
  have hs := hr.trans hrs
  have hsq : s ^ 2 ≤ (a k) ^ 2 := by
    have hh := positive_le_exception_magnitude a ha.1 k hpos i hik
    rw [hi] at hh
    have hh2 := sq_le_sq₀ hs.le (neg_nonneg.mpr hak.le) |>.2 hh
    simpa only [neg_sq] using hh2
  have hG : 0 < G := integral_tripleGainDensity_pos a ha.1 i k hik s r hr hrs (by rw [hi]) hsq
  obtain ⟨hhigh,hlow⟩ := hasDerivAt_triple s r s hrs
  obtain ⟨hhigh0,hlow0⟩ := triple_at_zero s r s hrs
  have hD0 : 0 < tripleDiscriminant s r s 0 := by
    simpa [tripleDiscriminant] using sq_pos_of_ne_zero (sub_pos.mpr hrs).ne'
  have hDc : Continuous (tripleDiscriminant s r s) := by unfold tripleDiscriminant; fun_prop
  have hDe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < tripleDiscriminant s r s e :=
    hDc.continuousAt.eventually (Ioi_mem_nhds hD0)
  have hhe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < tripleHigh s r s e :=
    hhigh.continuousAt.eventually (Ioi_mem_nhds (by rw [hhigh0]; exact hs))
  have hle : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < tripleLow s r s e :=
    hlow.continuousAt.eventually (Ioi_mem_nhds (by rw [hlow0]; exact hr))
  have hze : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s+e :=
    (by fun_prop : Continuous (fun e : ℝ => s+e)).continuousAt.eventually
      (Ioi_mem_nhds (by simpa using hs))
  have hineq : ∀ᶠ e in 𝓝[>] (0 : ℝ), G ≤ P e * H := by
    filter_upwards [hDe.filter_mono nhdsWithin_le_nhds,hhe.filter_mono nhdsWithin_le_nhds,
      hle.filter_mono nhdsWithin_le_nhds,hze.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with e hD hh hL hz he
    have hsum : tripleHigh s r s e + tripleLow s r s e + (s+e) = 2*s+r := by
      have h := triple_sum s r s e
      linarith only [h]
    have hnorm : (tripleHigh s r s e)^2+(tripleLow s r s e)^2+(s+e)^2 = 2*s^2+r^2 := by
      have h := triple_squares s r s e hD.le
      linarith only [h]
    have hb : replaceThree a i j l (tripleHigh s r s e) (tripleLow s r s e) (s+e) ∈
        fixedSignFiber k (a k) := by
      apply replaceThree_mem_fiber k (a k) a ha i j l hij hil hjl hik.symm hjk.symm hlk.symm
        _ _ _ hh.le hL.le hz.le
      · rw [hi,hj,hl]; linarith only [hsum]
      · rw [hi,hj,hl]; linarith only [hnorm]
    have hprod := triple_product_increment s r e hD.le
    have hlower := sectionIntegral_triple_lower a ha.1 i j l hij hil hjl s r
      (tripleHigh s r s e) (tripleLow s r s e) (s+e) (P e)
      hr hrs hi hj hl hsum hnorm hprod hb.1
    have hM := hmax _ hb
    have hepos : 0 < e := he
    have hp : 0 < P e := by
      dsimp [P]
      exact mul_pos (sq_pos_of_pos hepos) (by linarith only [hrs,hepos])
    have hgain : P e * (G-P e*H) ≤ 0 := by
      change sectionIntegral a + P e*G-(P e)^2*H ≤ _ at hlower
      nlinarith only [hlower,hM]
    by_contra hn
    have hpositive := mul_pos hp (sub_pos.mpr (lt_of_not_ge hn))
    exact (not_lt_of_ge hgain) hpositive
  have hlim : Tendsto (fun e : ℝ => P e*H) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => P e*H) := by dsimp [P]; fun_prop
    have hc0 : ContinuousAt (fun e : ℝ => P e*H) 0 := hc.continuousAt
    simpa [P] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : G ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hineq
  exact (not_le_of_gt hG) hzero

theorem fiber_one_large_positive {n : ℕ} (a : Fin n → ℝ) (k : Fin n)
    (ha : a ∈ fixedSignFiber k (a k)) (hak : a k < 0)
    (hpos : ∀ i, i ≠ k → 0 < a i)
    (hmax : ∀ b ∈ fixedSignFiber k (a k), sectionIntegral b ≤ sectionIntegral a) :
    ∃ j : Fin n, ∃ r s : ℝ, j ≠ k ∧ 0 < r ∧ r ≤ s ∧ a j = s ∧
      ∀ i, i ≠ k → i ≠ j → a i = r := by
  obtain ⟨L,C,r,s,hr,hrs,hstat,hvals,⟨p,hpk,hp⟩,⟨j,hjk,hj⟩,hderiv⟩ :=
    fiber_positive_two_values a k ha hak hpos hmax
  refine ⟨j,r,s,hjk,hr,hrs,hj,?_⟩
  intro i hik hij
  rcases hvals i hik with hi | hi
  · exact hi
  · by_cases hstrict : r < s
    · have hip : i ≠ p := by intro h; subst i; rw [hp] at hi; exact (ne_of_lt hstrict) hi
      have hpj : p ≠ j := by intro h; subst p; rw [hj] at hp; exact (ne_of_gt hstrict) hp
      exact False.elim (fiber_no_repeated_larger_positive a k ha hak hpos hmax i p j
        hip hij hpj hik hpk hjk s r hr hstrict hi hp hj)
    · have heq : r = s := le_antisymm hrs (le_of_not_gt hstrict)
      exact hi.trans heq.symm

#print axioms fiber_no_repeated_larger_positive
#print axioms fiber_one_large_positive
end SectionProof
