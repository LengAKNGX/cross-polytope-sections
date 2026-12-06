module

public import SectionProof.FiberTriples
public import SectionProof.FiberProfiles

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

/-- Interior first variation, obtained entirely from the quadratic support. -/
theorem fiber_triple_stationarity {n : ℕ} (k : Fin n) (c : ℝ)
    (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l)
    (hi : 0 < a i) (hj : 0 < a j) (hl : 0 < a l) (hji : a j < a i) :
    sectionGradient a i * a i * (a j - a l) +
      sectionGradient a j * a j * (a l - a i) +
      sectionGradient a l * a l * (a i - a j) = 0 := by
  let r := a i
  let s := a j
  let z := a l
  let G := fun e : ℝ => sectionGradient a i * ((tripleHigh r s z e) ^ 2 - r ^ 2) +
    sectionGradient a j * ((tripleLow r s z e) ^ 2 - s ^ 2) +
    sectionGradient a l * ((z + e) ^ 2 - z ^ 2)
  obtain ⟨hhigh,hlow⟩ := hasDerivAt_triple r s z hji
  obtain ⟨hhigh0,hlow0⟩ := triple_at_zero r s z hji
  have hG0 : G 0 = 0 := by simp [G,hhigh0,hlow0]
  have hD0 : 0 < tripleDiscriminant r s z 0 := by
    simpa [tripleDiscriminant] using sq_pos_of_ne_zero (sub_pos.mpr hji).ne'
  have hDc : Continuous (tripleDiscriminant r s z) := by unfold tripleDiscriminant; fun_prop
  have hDe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < tripleDiscriminant r s z e :=
    hDc.continuousAt.eventually (Ioi_mem_nhds hD0)
  have hhe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < tripleHigh r s z e :=
    hhigh.continuousAt.eventually (Ioi_mem_nhds (by rw [hhigh0]; exact hi))
  have hle : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < tripleLow r s z e :=
    hlow.continuousAt.eventually (Ioi_mem_nhds (by rw [hlow0]; exact hj))
  have hze : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < z + e :=
    (by fun_prop : Continuous (fun e : ℝ => z + e)).continuousAt.eventually
      (Ioi_mem_nhds (by simpa using hl))
  have hGM : IsLocalMax G 0 := by
    filter_upwards [hDe,hhe,hle,hze] with e hD hh hL hz
    have hb : replaceThree a i j l (tripleHigh r s z e) (tripleLow r s z e) (z + e) ∈
        fixedSignFiber k c := by
      apply replaceThree_mem_fiber k c a ha i j l hij hil hjl hki hkj hkl
        _ _ _ hh.le hL.le hz.le
      · exact triple_sum r s z e
      · exact triple_squares r s z e hD.le
    have hQ := fiber_maximizer_quadratic_max k c a ha hmax _ hb
    have hE : diagonalForm (sectionGradient a)
        (replaceThree a i j l (tripleHigh r s z e) (tripleLow r s z e) (z + e)) =
        diagonalForm (sectionGradient a) a + G e := by
      rw [replaceThree_diagonal _ _ _ _ _ hij hil hjl]
      dsimp [G,r,s,z]
      ring
    rw [hE] at hQ
    rw [hG0]
    linarith only [hQ]
  have hd : HasDerivAt G
      (2 * (sectionGradient a i * r * (s - z) + sectionGradient a j * s * (z - r) +
        sectionGradient a l * z * (r - s)) / (r - s)) 0 :=
    hasDerivAt_triple_gain r s z _ _ _ hji
  have hz := hGM.hasDerivAt_eq_zero hd
  have hgap : r - s ≠ 0 := (sub_pos.mpr hji).ne'
  have hnum := (div_eq_zero_iff).mp hz
  rcases hnum with hnum | hden
  · dsimp [r,s,z] at hnum
    linarith only [hnum]
  · exact False.elim (hgap hden)

theorem fiber_stationarity_multipliers {n : ℕ} (k : Fin n) (c : ℝ)
    (a : Fin n → ℝ) (ha : a ∈ fixedSignFiber k c)
    (hmax : ∀ x ∈ fixedSignFiber k c, sectionIntegral x ≤ sectionIntegral a)
    (hpos : ∀ l, l ≠ k → 0 < a l) (i j : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (hji : a j < a i) :
    ∃ L C : ℝ, ∀ l, l ≠ k → (sectionGradient a l - L) * a l = C := by
  let L := (sectionGradient a i * a i - sectionGradient a j * a j) / (a i - a j)
  let C := (a i * (sectionGradient a j * a j) - a j * (sectionGradient a i * a i)) / (a i - a j)
  have hgap : a i - a j ≠ 0 := (sub_pos.mpr hji).ne'
  have hij : i ≠ j := by intro h; subst i; exact lt_irrefl _ hji
  refine ⟨L,C,?_⟩
  intro l hlk
  by_cases hli : l = i
  · subst l; dsimp [L,C]; field_simp; ring
  · by_cases hlj : l = j
    · subst l; dsimp [L,C]; field_simp; ring
    · have ht := fiber_triple_stationarity k c a ha hmax i j l hij (Ne.symm hli) (Ne.symm hlj)
        hik.symm hjk.symm hlk.symm (hpos i hik) (hpos j hjk) (hpos l hlk) hji
      dsimp [L,C]
      field_simp
      nlinarith only [ht]

theorem fiber_profile_constant_of_stationarity {n : ℕ} (a : Fin n → ℝ)
    (k : Fin n) (L C : ℝ)
    (hstat : ∀ l, l ≠ k → (sectionGradient a l - L) * a l = C) :
    ∀ i j, i ≠ k → j ≠ k → fiberProfile a L (a i) = fiberProfile a L (a j) := by
  intro i j hik hjk
  rw [fiberProfile_coordinate,fiberProfile_coordinate]
  nlinarith only [hstat i hik,hstat j hjk]

#print axioms fiber_triple_stationarity
#print axioms fiber_stationarity_multipliers
end SectionProof
