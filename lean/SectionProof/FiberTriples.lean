module

public import SectionProof.FiberInsertion

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

noncomputable def tripleDiscriminant (r s z e : ℝ) : ℝ :=
  (r - s) ^ 2 + 2 * (r + s - 2 * z) * e - 3 * e ^ 2
noncomputable def tripleHigh (r s z e : ℝ) : ℝ :=
  (r + s - e + Real.sqrt (tripleDiscriminant r s z e)) / 2
noncomputable def tripleLow (r s z e : ℝ) : ℝ :=
  (r + s - e - Real.sqrt (tripleDiscriminant r s z e)) / 2

theorem triple_sum (r s z e : ℝ) :
    tripleHigh r s z e + tripleLow r s z e + (z + e) = r + s + z := by
  unfold tripleHigh tripleLow
  ring

theorem triple_squares (r s z e : ℝ) (h : 0 ≤ tripleDiscriminant r s z e) :
    (tripleHigh r s z e) ^ 2 + (tripleLow r s z e) ^ 2 + (z + e) ^ 2 =
      r ^ 2 + s ^ 2 + z ^ 2 := by
  have hs := Real.sq_sqrt h
  have hD : tripleDiscriminant r s z e = (r - s) ^ 2 + 2 * (r + s - 2 * z) * e - 3 * e ^ 2 := rfl
  unfold tripleHigh tripleLow
  nlinarith only [hs,hD]

theorem triple_at_zero (r s z : ℝ) (h : s < r) :
    tripleHigh r s z 0 = r ∧ tripleLow r s z 0 = s := by
  have hroot : Real.sqrt (tripleDiscriminant r s z 0) = r - s := by
    simp [tripleDiscriminant,Real.sqrt_sq (sub_nonneg.mpr h.le)]
  constructor <;> dsimp [tripleHigh,tripleLow] <;> rw [hroot] <;> ring

theorem hasDerivAt_triple (r s z : ℝ) (h : s < r) :
    HasDerivAt (tripleHigh r s z) ((s - z) / (r - s)) 0 ∧
      HasDerivAt (tripleLow r s z) ((z - r) / (r - s)) 0 := by
  have hgap : r - s ≠ 0 := (sub_pos.mpr h).ne'
  have hD : HasDerivAt (tripleDiscriminant r s z) (2 * (r + s - 2 * z)) 0 := by
    convert ((hasDerivAt_const 0 ((r - s) ^ 2)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (r + s - 2 * z)))).fun_sub
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 3) using 1
    · ext e; rfl
    · norm_num
  have hD0 : tripleDiscriminant r s z 0 ≠ 0 := by
    simpa [tripleDiscriminant] using pow_ne_zero 2 hgap
  have hroot : Real.sqrt (tripleDiscriminant r s z 0) = r - s := by
    simp [tripleDiscriminant,Real.sqrt_sq (sub_nonneg.mpr h.le)]
  have hsqrt := hD.sqrt hD0
  rw [hroot] at hsqrt
  have hsum : HasDerivAt (fun e : ℝ => r + s - e) (-1) 0 := by
    simpa using (hasDerivAt_const 0 (r + s)).fun_sub (hasDerivAt_id (0 : ℝ))
  constructor
  · convert (hsum.fun_add hsqrt).div_const 2 using 1
    · ext e; rfl
    · field_simp; ring
  · convert (hsum.fun_sub hsqrt).div_const 2 using 1
    · ext e; rfl
    · field_simp; ring

theorem hasDerivAt_triple_gain (r s z u v w : ℝ) (h : s < r) :
    HasDerivAt (fun e : ℝ => u * ((tripleHigh r s z e) ^ 2 - r ^ 2) +
      v * ((tripleLow r s z e) ^ 2 - s ^ 2) + w * ((z + e) ^ 2 - z ^ 2))
      (2 * (u * r * (s - z) + v * s * (z - r) + w * z * (r - s)) / (r - s)) 0 := by
  obtain ⟨hh,hl⟩ := hasDerivAt_triple r s z h
  obtain ⟨hzr,hzs⟩ := triple_at_zero r s z h
  have hz := ((hasDerivAt_id (0 : ℝ)).const_add z).fun_pow 2
  have hd := ((((hh.fun_pow 2).sub_const (r ^ 2)).const_mul u).fun_add
    (((hl.fun_pow 2).sub_const (s ^ 2)).const_mul v)).fun_add
    ((hz.sub_const (z ^ 2)).const_mul w)
  convert hd using 1
  · ext e; rfl
  · simp only [hzr,hzs,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,add_zero]
    field_simp

#print axioms hasDerivAt_triple_gain
end SectionProof
