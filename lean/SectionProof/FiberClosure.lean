module

public import SectionProof.FiberNoRepeatedLarge
public import SectionProof.FiberTransfer

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

theorem one_large_positive_single_parameter {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) (j k : Fin n) (hjk : j ≠ k)
    (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hj : a j = s)
    (hrest : ∀ i, i ≠ k → i ≠ j → a i = r) :
    ∃ tau : ℝ, 1 ≤ tau ∧ a = singleParameterVector n j k tau := by
  have hsum := sum_with_two_exceptions a j k hjk r hrest
  rw [ha.1,hj] at hsum
  have hneg : a k = -(((n : ℝ)-2)*r+s) := by linarith only [hsum]
  have hnorm := sum_with_two_exceptions (fun i => (a i)^2) j k hjk (r^2)
    (fun i hik hij => by rw [hrest i hik hij])
  rw [ha.2,hneg,hj,neg_sq] at hnorm
  let tau := s/r
  have htau : 1 ≤ tau := (le_div_iff₀ hr).2 (by simpa using hrs)
  have hs : s = tau*r := by dsimp [tau]; field_simp
  have hunit : r^2*normalDenominator n tau=1 := by
    calc
      _ = (((n : ℝ)-2)*r+s)^2+s^2+((n : ℝ)-2)*r^2 := by
        rw [hs]; unfold normalDenominator; ring
      _ = 1 := hnorm.symm
  have hD := normalDenominator_pos n hn tau htau
  have hsqrt : 0 < Real.sqrt (normalDenominator n tau) := Real.sqrt_pos.2 hD
  have hrootSq : (r*Real.sqrt (normalDenominator n tau))^2=1 := by
    rw [mul_pow,Real.sq_sqrt hD.le]; exact hunit
  have hroot : r*Real.sqrt (normalDenominator n tau)=1 := by
    nlinarith only [hrootSq,mul_pos hr hsqrt]
  have hrform : r=1/Real.sqrt (normalDenominator n tau) := (eq_div_iff hsqrt.ne').2 hroot
  refine ⟨tau,htau,?_⟩
  funext i
  by_cases hik : i = k
  · subst i
    simp only [singleParameterVector,ite_true]
    rw [hneg,hs,hrform]
    ring
  · by_cases hij : i = j
    · subst i
      simp only [singleParameterVector,ite_eq_right hjk,ite_true]
      rw [hj,hs,hrform]
      ring
    · simp only [singleParameterVector,ite_eq_right hik,ite_eq_right hij]
      rw [hrest i hik hij,hrform]

/-- The fixed-coordinate envelope is now proved, rather than supplied as
an argument to the stability theorem. -/
theorem fiberEnvelopeStatement_proved : FiberEnvelopeStatement := by
  intro m hm a ha k hk hpos
  obtain ⟨b,hb,hbk,hpb,hI,hmax⟩ := exists_positive_fixedSignFiber_maximizer (by omega) a ha k hk hpos
  have hbmem : b ∈ fixedSignFiber k (b k) := ⟨hb,rfl,fun i hi => (hpb i hi).le⟩
  have hmaxb : ∀ x ∈ fixedSignFiber k (b k), sectionIntegral x ≤ sectionIntegral b := by
    rw [hbk]; exact hmax
  obtain ⟨j,r,s,hjk,hr,hrs,hj,hrest⟩ :=
    fiber_one_large_positive b k hbmem (by rw [hbk]; exact hk) hpb hmaxb
  obtain ⟨tau,htau,hform⟩ := one_large_positive_single_parameter (by omega) b hb j k hjk r s hr hrs hj hrest
  refine ⟨j,tau,hjk,htau,?_,?_⟩
  · exact hbk.symm.trans (congrFun hform k)
  · have hval : sectionIntegral b = scalarSectionIntegral m tau := by
      rw [hform,singleParameterVector_integral (by omega) j k hjk tau htau]
      simp
    rw [hval] at hI
    exact hI

theorem uniform_orbit_quadratic_stability_signed (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ v : Fin n → ℝ, ExtremalOrbit v ∧
      Real.exp (-1)/519200 * min (squaredDistance a v) (squaredDistance a (fun i => -v i)) ≤
        maxSectionValue n - sectionIntegral a := by
  obtain ⟨m,heq⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  subst n
  exact uniform_orbit_stability_of_fiber_envelope fiberEnvelopeStatement_proved m (by omega) a ha

theorem regularOrbit_neg {n : ℕ} (v : Fin n → ℝ) (hv : RegularOrbit v) :
    RegularOrbit (fun i => -v i) := by
  obtain ⟨j,k,hjk,hv | hv⟩ := hv
  · exact ⟨j,k,hjk,Or.inr (by rw [hv])⟩
  · refine ⟨j,k,hjk,Or.inl ?_⟩
    funext i
    simp [hv]

/-- Unconditional dimension-free Euclidean stability of the final extremizer
orbit. There is no FiberEnvelopeStatement premise. -/
theorem uniform_orbit_quadratic_stability (n : ℕ) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) :
    ∃ v : Fin n → ℝ, ExtremalOrbit v ∧
      Real.exp (-1)/519200 * squaredDistance a v ≤ maxSectionValue n - sectionIntegral a := by
  obtain ⟨v,hv,hbound⟩ := uniform_orbit_quadratic_stability_signed n hn a ha
  by_cases hd : squaredDistance a v ≤ squaredDistance a (fun i => -v i)
  · rw [min_eq_left hd] at hbound
    exact ⟨v,hv,hbound⟩
  · rw [min_eq_right (le_of_not_ge hd)] at hbound
    have hvR : RegularOrbit v := by
      unfold ExtremalOrbit at hv
      rw [ite_eq_right (by omega : ¬n<6)] at hv
      exact hv
    have hneg : ExtremalOrbit (fun i => -v i) := by
      unfold ExtremalOrbit
      rw [ite_eq_right (by omega : ¬n<6)]
      exact regularOrbit_neg v hvR
    exact ⟨(fun i => -v i),hneg,hbound⟩

#print axioms fiberEnvelopeStatement_proved
#print axioms uniform_orbit_quadratic_stability
end SectionProof
