import KacSecondMomentLimitSet.SecondMomentOutsideDiskTail

set_option autoImplicit false

open MeasureTheory Metric Complex Finset KacLimitSet2611 KacFiniteMomentLimitSet Set
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem second_moment_outside_finite_disks {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (J : Finset ℕ) {m M : ℕ} (hJ : ∀ j ∈ J, j < m ∨ M ≤ j) (hm : 0 < m) (hmM : m ≤ M)
    (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1) (C : Finset ℝ) {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h)
    (hC : ∀ u ∈ C, 2 ≤ u) (hLeft : ∀ u ∈ C, (1/2)*Real.log (m : ℝ)+R+1/4 ≤ u)
    (hRight : ∀ u ∈ C, u ≤ (1/2)*Real.log (M : ℝ)-R-1/4) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤
      160*(C.card : ℝ)*Real.exp (-2*R)/h^2 ∧
      ∀ ξ ∉ E, ∀ t : Bool, ∀ u ∈ C, ∀ z : ℂ, ‖z-(u : ℂ)‖ ≤ 1/8 → ‖finiteIidKacField J (β t) ξ z‖ ≤ h := by
  classical
  have hEach (i : C × Bool) := second_moment_outside_disk_tail hM hMean hSecond J hJ hm hmM
    (hβ i.2) (hC i.1 i.1.property) hR hh (hLeft i.1 i.1.property) (hRight i.1 i.1.property)
  choose E hE hProb hGood using hEach
  refine ⟨⋃ i : C × Bool, E i,MeasurableSet.iUnion hE,?_,?_⟩
  · exact (measureReal_iUnion_fintype_le E).trans ((sum_le_sum (fun i _ => hProb i)).trans_eq (by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring))
  · intro ξ hξ t u hu z hz
    exact hGood (⟨u,hu⟩,t) ξ (fun h => hξ (Set.mem_iUnion.mpr ⟨(⟨u,hu⟩,t),h⟩)) z hz

end KacSecondMomentLimitSet
