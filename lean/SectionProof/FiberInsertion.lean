module

public import SectionProof.FiberExistence
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace SectionProof

noncomputable def replaceThree {n : ℕ} (a : Fin n → ℝ) (i j l : Fin n)
    (x y z : ℝ) (u : Fin n) : ℝ :=
  if u = i then x else if u = j then y else if u = l then z else a u

theorem replaceThree_sum_map {n : ℕ} (a : Fin n → ℝ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x y z : ℝ) (f : ℝ → ℝ) :
    (∑ u, f (replaceThree a i j l x y z u)) =
      (∑ u, f (a u)) + (f x - f (a i)) + (f y - f (a j)) + (f z - f (a l)) := by
  classical
  have hp (u : Fin n) : f (replaceThree a i j l x y z u) = f (a u) +
      (if u = i then f x - f (a i) else 0) +
      (if u = j then f y - f (a j) else 0) +
      (if u = l then f z - f (a l) else 0) := by
    by_cases hui : u = i
    · subst u; simp [replaceThree,hij,hil]
    · by_cases huj : u = j
      · subst u; simp [replaceThree,hui,hjl]
      · by_cases hul : u = l
        · subst u; simp [replaceThree,hui,huj]
        · simp [replaceThree,hui,huj,hul]
  simp_rw [hp,Finset.sum_add_distrib]
  simp

theorem replaceThree_admissible {n : ℕ} (a : Fin n → ℝ) (ha : Admissible a)
    (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x y z : ℝ)
    (hsum : x + y + z = a i + a j + a l)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = (a i) ^ 2 + (a j) ^ 2 + (a l) ^ 2) :
    Admissible (replaceThree a i j l x y z) := by
  constructor
  · have h := replaceThree_sum_map a i j l hij hil hjl x y z (fun x => x)
    rw [h,ha.1]
    linarith
  · have h := replaceThree_sum_map a i j l hij hil hjl x y z (fun x => x ^ 2)
    rw [h,ha.2]
    linarith

theorem replaceThree_mem_fiber {n : ℕ} (k : Fin n) (c : ℝ) (a : Fin n → ℝ)
    (ha : a ∈ fixedSignFiber k c) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = a i + a j + a l)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = (a i) ^ 2 + (a j) ^ 2 + (a l) ^ 2) :
    replaceThree a i j l x y z ∈ fixedSignFiber k c := by
  refine ⟨replaceThree_admissible a ha.1 i j l hij hil hjl x y z hsum hsq,?_,?_⟩
  · simpa [replaceThree,hki,hkj,hkl] using ha.2.1
  · intro u huk
    by_cases hui : u = i
    · simpa [replaceThree,hui] using hx
    · by_cases huj : u = j
      · simpa [replaceThree,hui,huj,hij.symm] using hy
      · by_cases hul : u = l
        · simpa [replaceThree,hui,huj,hul,hil.symm,hjl.symm] using hz
        · simpa [replaceThree,hui,huj,hul] using ha.2.2 u huk

theorem replaceThree_diagonal {n : ℕ} (w a : Fin n → ℝ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x y z : ℝ) :
    diagonalForm w (replaceThree a i j l x y z) = diagonalForm w a +
      w i * (x ^ 2 - (a i) ^ 2) + w j * (y ^ 2 - (a j) ^ 2) +
      w l * (z ^ 2 - (a l) ^ 2) := by
  classical
  have hp (u : Fin n) : w u * (replaceThree a i j l x y z u) ^ 2 =
      w u * (a u) ^ 2 + (if u = i then w i * (x ^ 2 - (a i) ^ 2) else 0) +
      (if u = j then w j * (y ^ 2 - (a j) ^ 2) else 0) +
      (if u = l then w l * (z ^ 2 - (a l) ^ 2) else 0) := by
    by_cases hui : u = i
    · subst u; simp [replaceThree,hij,hil]; ring
    · by_cases huj : u = j
      · subst u; simp [replaceThree,hui,hjl]; ring
      · by_cases hul : u = l
        · subst u; simp [replaceThree,hui,huj]; ring
        · simp [replaceThree,hui,huj,hul]
  unfold diagonalForm
  simp_rw [hp,Finset.sum_add_distrib]
  simp

noncomputable def insertionDiscriminant (r s e : ℝ) : ℝ :=
  (r - s) ^ 2 + 2 * (r + s) * e - 3 * e ^ 2
noncomputable def insertionHigh (r s e : ℝ) : ℝ :=
  (r + s - e + Real.sqrt (insertionDiscriminant r s e)) / 2
noncomputable def insertionLow (r s e : ℝ) : ℝ :=
  (r + s - e - Real.sqrt (insertionDiscriminant r s e)) / 2

theorem insertion_sum (r s e : ℝ) : insertionHigh r s e + insertionLow r s e + e = r + s := by
  unfold insertionHigh insertionLow
  ring

theorem insertion_squares (r s e : ℝ) (h : 0 ≤ insertionDiscriminant r s e) :
    (insertionHigh r s e) ^ 2 + (insertionLow r s e) ^ 2 + e ^ 2 = r ^ 2 + s ^ 2 := by
  have hh := Real.sq_sqrt h
  unfold insertionHigh insertionLow
  have he : insertionDiscriminant r s e = (r - s) ^ 2 + 2 * (r + s) * e - 3 * e ^ 2 := rfl
  nlinarith [he]

theorem insertion_at_zero (r s : ℝ) (h : s < r) :
    insertionHigh r s 0 = r ∧ insertionLow r s 0 = s := by
  have hroot : Real.sqrt (insertionDiscriminant r s 0) = r - s := by
    simp [insertionDiscriminant,Real.sqrt_sq (sub_nonneg.mpr h.le)]
  constructor <;> dsimp [insertionHigh,insertionLow] <;> rw [hroot] <;> ring

theorem hasDerivAt_insertion (r s : ℝ) (h : s < r) :
    HasDerivAt (insertionHigh r s) (s / (r - s)) 0 ∧
      HasDerivAt (insertionLow r s) (-r / (r - s)) 0 := by
  have hgap : r - s ≠ 0 := (sub_pos.mpr h).ne'
  have hD : HasDerivAt (insertionDiscriminant r s) (2 * (r + s)) 0 := by
    convert ((hasDerivAt_const 0 ((r - s) ^ 2)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (r + s)))).fun_sub
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 3) using 1
    · ext e; rfl
    · norm_num
  have hD0 : insertionDiscriminant r s 0 ≠ 0 := by simpa [insertionDiscriminant] using pow_ne_zero 2 hgap
  have hroot : Real.sqrt (insertionDiscriminant r s 0) = r - s := by
    simp [insertionDiscriminant,Real.sqrt_sq (sub_nonneg.mpr h.le)]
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

/-- Direct positive first variation of the fixed quadratic support. -/
theorem hasDerivAt_insertion_gain (r s u v w : ℝ) (h : s < r) :
    HasDerivAt (fun e : ℝ => u * ((insertionHigh r s e) ^ 2 - r ^ 2) +
      v * ((insertionLow r s e) ^ 2 - s ^ 2) + w * e ^ 2)
      (2 * r * s * (u - v) / (r - s)) 0 := by
  obtain ⟨hh,hl⟩ := hasDerivAt_insertion r s h
  obtain ⟨hzr,hzs⟩ := insertion_at_zero r s h
  have hd := (((hh.fun_pow 2).sub_const (r ^ 2)).const_mul u).fun_add
    (((hl.fun_pow 2).sub_const (s ^ 2)).const_mul v)
  have hd2 := hd.fun_add (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul w)
  convert hd2 using 1
  · ext e; rfl
  · simp only [hzr,hzs,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,mul_zero,add_zero]
    field_simp
    ring

#print axioms replaceThree_mem_fiber
#print axioms hasDerivAt_insertion_gain

end SectionProof
