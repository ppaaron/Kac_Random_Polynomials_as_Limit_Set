import KacFiniteMomentLimitSet.TwoEventExponentialIntersection
import KacLimitSet2611.FiniteLabelProbabilityAggregation

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem measureReal_two_family_joint_union_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (E F : ι → Set Ω) (h : ι → ℝ) {A Λ : ℝ} (hA : 0 ≤ A)
    (hFirst : ∀ W : Finset ι, P.real (⋂ i ∈ W, E i) ≤ Real.exp (-(2 * A * ∑ i ∈ W, h i)))
    (hSecond : ∀ W : Finset ι, P.real (⋂ i ∈ W, F i) ≤ Real.exp (-(2 * A * ∑ i ∈ W, h i)))
    (hWeight : ∀ i, 2 * Real.exp (-(A * h i)) ≤ Real.exp (-(Λ * h i))) :
    P.real (⋂ i, E i ∪ F i) ≤ Real.exp (-(Λ * ∑ i, h i)) := by
  classical
  let Event (i : ι) (v : Bool) := if v then F i else E i
  let w (i : ι) (_ : Bool) := Real.exp (-(A * h i))
  have hFixed (u : ι → Bool) : P.real (⋂ i, Event i (u i)) ≤ ∏ i, w i (u i) := by
    let W := (Finset.univ : Finset ι).filter (fun i => u i = false)
    let R := (Finset.univ : Finset ι).filter (fun i => ¬u i = false)
    let M := ⋂ i, Event i (u i)
    have hSubE : M ⊆ ⋂ i ∈ W, E i := by
      intro ω hω
      apply Set.mem_iInter.mpr
      intro i
      apply Set.mem_iInter.mpr
      intro hi
      have hu := (Finset.mem_filter.mp hi).2
      simpa only [Event, hu, Bool.false_eq_true, ite_false] using Set.mem_iInter.mp hω i
    have hSubF : M ⊆ ⋂ i ∈ R, F i := by
      intro ω hω
      apply Set.mem_iInter.mpr
      intro i
      apply Set.mem_iInter.mpr
      intro hi
      have hne := (Finset.mem_filter.mp hi).2
      have hu : u i = true := by cases hq : u i <;> simp_all
      simpa only [Event, hu, ite_true] using Set.mem_iInter.mp hω i
    have hOne := (measureReal_mono hSubE).trans (hFirst W)
    have hTwo := (measureReal_mono hSubF).trans (hSecond R)
    have hMixed := measureReal_inter_le_exp_half_sum M M hA hOne hTwo
    simp only [Set.inter_self] at hMixed
    have hSum : (∑ i ∈ W, h i) + (∑ i ∈ R, h i) = ∑ i, h i :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => u i = false) h
    rw [hSum] at hMixed
    refine hMixed.trans_eq ?_
    rw [← Real.exp_sum]
    congr 1
    simp only [w, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hEvent : (⋂ i, E i ∪ F i) = ⋂ i, ⋃ v : Bool, Event i v := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hω i
      rcases hω i with he | hf
      · exact ⟨false, he⟩
      · exact ⟨true, hf⟩
    · intro hω i
      obtain ⟨v, hv⟩ := hω i
      cases v
      · exact Or.inl hv
      · exact Or.inr hv
  rw [hEvent]
  refine (measureReal_iInter_iUnion_le_prod_sum_of_selected_bound Event w hFixed).trans ?_
  calc
    _ ≤ ∏ i, Real.exp (-(Λ * h i)) := by
      apply Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun v _ => (Real.exp_pos _).le))
      intro i _
      simpa only [w, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] using hWeight i
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]

theorem two_exp_rate_absorb {L h : ℝ} (hh : 1 ≤ L * h) :
    2 * Real.exp (-(2 * L * h)) ≤ Real.exp (-(L * h)) := by
  have hExp : (2 : ℝ) ≤ Real.exp (L * h) := by linarith only [hh, Real.add_one_le_exp (L * h)]
  calc
    _ ≤ Real.exp (L * h) * Real.exp (-(2 * L * h)) := mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
