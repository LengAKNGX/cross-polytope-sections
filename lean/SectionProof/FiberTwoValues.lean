module

public import SectionProof.FiberStationarity
public import SectionProof.FiberInterior

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace SectionProof

theorem fiber_positive_two_values {n : ℕ} (a : Fin n → ℝ) (k : Fin n)
    (ha : a ∈ fixedSignFiber k (a k)) (hak : a k < 0)
    (hpos : ∀ i, i ≠ k → 0 < a i)
    (hmax : ∀ b ∈ fixedSignFiber k (a k), sectionIntegral b ≤ sectionIntegral a) :
    ∃ L C r s : ℝ, 0 < r ∧ r ≤ s ∧
      (∀ i, i ≠ k → (sectionGradient a i - L) * a i = C) ∧
      (∀ i, i ≠ k → a i = r ∨ a i = s) ∧
      (∃ i, i ≠ k ∧ a i = r) ∧ (∃ i, i ≠ k ∧ a i = s) ∧
      (r < s → profileDerivative a s + L + sectionIntegral a / 2 < 0) := by
  classical
  obtain ⟨j,l,hjl,hj,hl⟩ := admissible_has_two_nonzero a ha.1
  have hne : (Finset.univ.erase k : Finset (Fin n)).Nonempty := by
    by_cases hjk : j = k
    · exact ⟨l,by simp [show l ≠ k from fun h => hjl (hjk.trans h.symm)]⟩
    · exact ⟨j,by simp [hjk]⟩
  obtain ⟨imax,himax,hupper⟩ := Finset.exists_max_image (Finset.univ.erase k) a hne
  obtain ⟨imin,himin,hlower⟩ := Finset.exists_min_image (Finset.univ.erase k) a hne
  have himaxk : imax ≠ k := Finset.ne_of_mem_erase himax
  have himink : imin ≠ k := Finset.ne_of_mem_erase himin
  have hs : 0 < a imax := hpos imax himaxk
  have hr : 0 < a imin := hpos imin himink
  have hrs : a imin ≤ a imax := hlower imax himax
  by_cases hstrict : a imin < a imax
  · obtain ⟨L,C,hstat⟩ := fiber_stationarity_multipliers k (a k) a ha hmax hpos
      imax imin himaxk himink hstrict
    have hlevel := fiber_profile_constant_of_stationarity a k L C hstat
    have hsq : (a imax) ^ 2 ≤ (a k) ^ 2 := by
      have hh := positive_le_exception_magnitude a ha.1 k hpos imax himaxk
      have hh2 := sq_le_sq₀ hs.le (neg_nonneg.mpr hak.le) |>.2 hh
      simpa only [neg_sq] using hh2
    have hf := strictConcaveOn_fiberProfile a ha.1 imax k himaxk (a imax) L hs le_rfl hsq
    refine ⟨L,C,a imin,a imax,hr,hrs,hstat,?_,⟨imin,himink,rfl⟩,⟨imax,himaxk,rfl⟩,?_⟩
    · intro i hik
      have hi : i ∈ Finset.univ.erase k := by simp [hik]
      have hlo := hlower i hi
      have hhi := hupper i hi
      by_cases hei : a i = a imin
      · exact Or.inl hei
      · by_cases hes : a i = a imax
        · exact Or.inr hes
        · have hrsi : a imin < a i := lt_of_le_of_ne hlo (Ne.symm hei)
          have hist : a i < a imax := lt_of_le_of_ne hhi hes
          exact False.elim (strictConcave_no_three_equal hf (a imin) (a i) (a imax)
            ⟨hr,hrs⟩ ⟨hs,le_rfl⟩ hrsi hist (hlevel imin i himink hik) (hlevel i imax hik himaxk))
    · intro h
      exact fiberProfile_larger_root_deriv_neg a ha.1 imax k himaxk (a imax) L hs le_rfl hsq
        (a imin) hr h (hlevel imin imax himink himaxk)
  · have heq : a imin = a imax := le_antisymm hrs (le_of_not_gt hstrict)
    have hall : ∀ i, i ≠ k → a i = a imin := by
      intro i hik
      have hi : i ∈ Finset.univ.erase k := by simp [hik]
      exact le_antisymm ((hupper i hi).trans heq.symm.le) (hlower i hi)
    refine ⟨sectionGradient a imin,0,a imin,a imin,hr,le_rfl,?_,?_,⟨imin,himink,rfl⟩,⟨imin,himink,rfl⟩,?_⟩
    · intro i hik
      have hg := sectionGradient_eq_of_sq_eq a i imin (by rw [hall i hik])
      rw [hg,sub_self,zero_mul]
    · intro i hik; exact Or.inl (hall i hik)
    · intro h; exact False.elim (lt_irrefl _ h)

theorem exists_two_value_fixedSignFiber_maximizer {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (ha : Admissible a) (k : Fin n) (hk : a k < 0)
    (hpos : ∀ i, i ≠ k → 0 < a i) :
    ∃ b : Fin n → ℝ, Admissible b ∧ b k = a k ∧ (∀ i, i ≠ k → 0 < b i) ∧
      sectionIntegral a ≤ sectionIntegral b ∧
      (∀ x ∈ fixedSignFiber k (a k), sectionIntegral x ≤ sectionIntegral b) ∧
      ∃ r s : ℝ, 0 < r ∧ r ≤ s ∧ (∀ i, i ≠ k → b i = r ∨ b i = s) := by
  obtain ⟨b,hb,hbk,hpb,hI,hmax⟩ := exists_positive_fixedSignFiber_maximizer hn a ha k hk hpos
  have hbmem : b ∈ fixedSignFiber k (b k) := ⟨hb,rfl,fun i hi => (hpb i hi).le⟩
  have hmaxb : ∀ x ∈ fixedSignFiber k (b k), sectionIntegral x ≤ sectionIntegral b := by
    rw [hbk]; exact hmax
  obtain ⟨L,C,r,s,hr,hrs,hstat,hvals,hrw,hsw,hderiv⟩ :=
    fiber_positive_two_values b k hbmem (by rw [hbk]; exact hk) hpb hmaxb
  exact ⟨b,hb,hbk,hpb,hI,hmax,r,s,hr,hrs,hvals⟩

#print axioms fiber_positive_two_values
#print axioms exists_two_value_fixedSignFiber_maximizer
end SectionProof
