module

public import SectionProof.FiberTriples

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

noncomputable def tripleDen (x y z t : ℝ) : ℝ :=
  (1 + x ^ 2 * t ^ 2) * (1 + y ^ 2 * t ^ 2) * (1 + z ^ 2 * t ^ 2)

theorem replaceThree_product_map {n : ℕ} (a : Fin n → ℝ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x y z : ℝ) (f : ℝ → ℝ)
    (hi : f (a i) ≠ 0) (hj : f (a j) ≠ 0) (hl : f (a l) ≠ 0) :
    (∏ u, f (replaceThree a i j l x y z u)) =
      (∏ u, f (a u)) * (f x / f (a i)) * (f y / f (a j)) * (f z / f (a l)) := by
  classical
  have hp (u : Fin n) : f (replaceThree a i j l x y z u) = f (a u) *
      (if u = i then f x / f (a i) else 1) *
      (if u = j then f y / f (a j) else 1) *
      (if u = l then f z / f (a l) else 1) := by
    by_cases hui : u = i
    · subst u; simp [replaceThree,hij,hil]; field_simp
    · by_cases huj : u = j
      · subst u; simp [replaceThree,hui,hjl]; field_simp
      · by_cases hul : u = l
        · subst u; simp [replaceThree,hui,huj]; field_simp
        · simp [replaceThree,hui,huj,hul]
  simp_rw [hp,Finset.prod_mul_distrib]
  simp

theorem replaceThree_kernel_ratio {n : ℕ} (a : Fin n → ℝ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x y z t : ℝ) :
    sectionKernel (replaceThree a i j l x y z) t =
      sectionKernel a t * (tripleDen (a i) (a j) (a l) t / tripleDen x y z t) := by
  have hh := replaceThree_product_map a i j l hij hil hjl x y z
    (fun v : ℝ => (1 + v ^ 2 * t ^ 2)⁻¹) (by positivity) (by positivity) (by positivity)
  change sectionKernel (replaceThree a i j l x y z) t = _ at hh
  rw [hh]
  unfold tripleDen
  field_simp
  simp only [sectionKernel,one_div]

theorem tripleDen_symmetric (x y z t : ℝ) :
    tripleDen x y z t = 1 + ((x + y + z) ^ 2 - 2 * (x*y + x*z + y*z)) * t ^ 2 +
      ((x*y + x*z + y*z) ^ 2 - 2 * (x+y+z) * (x*y*z)) * t ^ 4 + (x*y*z) ^ 2 * t ^ 6 := by
  unfold tripleDen
  ring

theorem tripleDen_moment_increment (s r x y z h t : ℝ)
    (hsum : x + y + z = 2*s + r)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 2*s ^ 2 + r ^ 2)
    (hprod : x*y*z = s ^ 2*r + h) :
    tripleDen x y z t - tripleDen s r s t =
      h * (-2*(2*s+r)*t ^ 4 + (2*s ^ 2*r+h)*t ^ 6) := by
  have hpair : x*y+x*z+y*z = s ^ 2+2*s*r := by
    have hh := congrArg (fun v : ℝ => v ^ 2) hsum
    nlinarith only [hh,hsq]
  rw [tripleDen_symmetric x y z t,tripleDen_symmetric s r s t,hsum,hpair,hprod]
  ring

theorem triple_product_increment (s r e : ℝ) (hD : 0 ≤ tripleDiscriminant s r s e) :
    tripleHigh s r s e * tripleLow s r s e * (s+e) = s ^ 2*r + e ^ 2*(s-r+e) := by
  have hsqrt := Real.sq_sqrt hD
  have hDdef : tripleDiscriminant s r s e = (s-r)^2+2*(r-s)*e-3*e^2 := by
    unfold tripleDiscriminant; ring
  have hpair : tripleHigh s r s e * tripleLow s r s e = s*r-r*e+e^2 := by
    unfold tripleHigh tripleLow
    nlinarith only [hsqrt,hDdef]
  rw [hpair]
  ring

noncomputable def tripleGainDensity {n : ℕ} (a : Fin n → ℝ) (s r t : ℝ) : ℝ :=
  2*t^4*(2*s+r-s^2*r*t^2)*sectionKernel a t / tripleDen s r s t
noncomputable def tripleErrorDensity {n : ℕ} (a : Fin n → ℝ) (s r t : ℝ) : ℝ :=
  t^6*sectionKernel a t / tripleDen s r s t

theorem sectionKernel_triple_lower {n : ℕ} (a : Fin n → ℝ) (i j l : Fin n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (s r x y z h t : ℝ)
    (hi : a i = s) (hj : a j = r) (hl : a l = s)
    (hsum : x+y+z=2*s+r) (hsq : x^2+y^2+z^2=2*s^2+r^2)
    (hprod : x*y*z=s^2*r+h) :
    sectionKernel a t + h*tripleGainDensity a s r t - h^2*tripleErrorDensity a s r t ≤
      sectionKernel (replaceThree a i j l x y z) t := by
  have hOld : 0 < tripleDen s r s t := by unfold tripleDen; positivity
  have hNew : 0 < tripleDen x y z t := by unfold tripleDen; positivity
  have hid := tripleDen_moment_increment s r x y z h t hsum hsq hprod
  have hh := mul_le_mul_of_nonneg_left
    (reciprocal_quadratic_lower (tripleDen s r s t) (tripleDen x y z t) hOld hNew)
    (sectionKernel_pos a t).le
  rw [replaceThree_kernel_ratio a i j l hij hil hjl,hi,hj,hl]
  apply le_trans (le_of_eq ?_) hh
  rw [hid]
  unfold tripleGainDensity tripleErrorDensity
  ring

#print axioms sectionKernel_triple_lower
end SectionProof
