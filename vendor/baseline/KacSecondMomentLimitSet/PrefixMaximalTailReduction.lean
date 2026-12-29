import KacSecondMomentLimitSet.FirstPrefixCrossing

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem prefix_maximal_abs_tail_reduction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P) (N : ℕ) (t : ℝ)
    (hTail : ∀ j ≤ N, (1/2 : ℝ) ≤ P.real {ω | |realPrefixSum (fun i => X (j+i)) (N-j) ω| < t/2}) :
    P.real {ω | ∃ j ≤ N, t ≤ |realPrefixSum X j ω|} ≤
      2*P.real {ω | t/2 ≤ |realPrefixSum X N ω|} := by
  classical
  let E (j : Fin (N+1)) := firstRealPrefixCrossing X t j.val
  let G (j : Fin (N+1)) : Set Ω := {ω | |realPrefixSum (fun i => X (j.val+i)) (N-j.val) ω| < t/2}
  let J (j : Fin (N+1)) := E j ∩ G j
  let B : Set Ω := {ω | ∃ j ≤ N, t ≤ |realPrefixSum X j ω|}
  let F : Set Ω := {ω | t/2 ≤ |realPrefixSum X N ω|}
  have hE (j : Fin (N+1)) : MeasurableSet (E j) := measurableSet_firstRealPrefixCrossing hX t j.val
  have hG (j : Fin (N+1)) : MeasurableSet (G j) :=
    measurableSet_lt (measurable_realPrefixSum (fun i => hX (j.val+i)) (N-j.val)).abs measurable_const
  have hJ (j : Fin (N+1)) : MeasurableSet (J j) := (hE j).inter (hG j)
  have hF : MeasurableSet F := measurableSet_le measurable_const (measurable_realPrefixSum hX N).abs
  have hCover : B ⊆ ⋃ j, E j := by
    rintro ω ⟨j,hj,hBig⟩
    have hExists : ∃ k, t ≤ |realPrefixSum X k ω| := ⟨j,hBig⟩
    let k := Nat.find hExists
    have hk : k ≤ N := (Nat.find_min' hExists hBig).trans hj
    refine Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,Nat.find_spec hExists,?_⟩
    intro i hi
    exact lt_of_not_ge (Nat.find_min hExists hi)
  have hUnique (ω : Ω) (i j : Fin (N+1)) (hi : ω ∈ J i) (hj : ω ∈ J j) : i = j :=
    Fin.ext (first_real_prefix_crossing_unique hi.1 hj.1)
  have hSub (j : Fin (N+1)) : J j ⊆ F := by
    intro ω hω
    have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
    have hSplit : realPrefixSum X N ω = realPrefixSum X j.val ω +
        realPrefixSum (fun i => X (j.val+i)) (N-j.val) ω := by
      unfold realPrefixSum
      conv_lhs => rw [←Nat.add_sub_of_le hj]
      rw [Finset.sum_range_add]
    have hAbs := abs_add_le (realPrefixSum X N ω) (-realPrefixSum (fun i => X (j.val+i)) (N-j.val) ω)
    rw [abs_neg,show realPrefixSum X N ω + -realPrefixSum (fun i => X (j.val+i)) (N-j.val) ω =
      realPrefixSum X j.val ω by linarith only [hSplit]] at hAbs
    have hBig : t ≤ |realPrefixSum X j.val ω| := hω.1.1
    have hSmall : |realPrefixSum (fun i => X (j.val+i)) (N-j.val) ω| < t/2 := hω.2
    change t/2 ≤ |realPrefixSum X N ω|
    linarith
  have hFactor (j : Fin (N+1)) : P.real (E j) ≤ 2*P.real (J j) := by
    have hProduct : P.real (J j) = P.real (E j)*P.real (G j) :=
      first_real_prefix_crossing_tail_probability_product hX hInd t j.val (N-j.val)
        (measurableSet_lt measurable_id.abs measurable_const)
    have hGood := hTail j.val (Nat.le_of_lt_succ j.isLt)
    have hMul := mul_le_mul_of_nonneg_left hGood (show 0 ≤ P.real (E j) from measureReal_nonneg)
    change P.real (E j)*(1/2) ≤ P.real (E j)*P.real (G j) at hMul
    linarith
  have hPoint (ω : Ω) : (∑ j : Fin (N+1), (J j).indicator (fun _ => (1 : ℝ)) ω) ≤ F.indicator (fun _ => 1) ω := by
    by_cases hExists : ∃ j, ω ∈ J j
    · obtain ⟨j,hj⟩ := hExists
      rw [Finset.sum_eq_single j,Set.indicator_of_mem hj,Set.indicator_of_mem (hSub j hj)]
      · intro i hi hij
        exact Set.indicator_of_notMem (fun h => hij (hUnique ω i j h hj)) _
      · simp
    · simp only [Set.indicator_of_notMem (fun h => hExists ⟨_,h⟩),Finset.sum_const_zero]
      by_cases hω : ω ∈ F <;> simp [hω]
  have hSum : (∑ j : Fin (N+1), P.real (J j)) ≤ P.real F := by
    have hInt (j : Fin (N+1)) : Integrable ((J j).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const 1).indicator (hJ j)
    have h := integral_mono (integrable_finset_sum _ (fun j _ => hInt j))
      ((integrable_const 1).indicator hF) hPoint
    rw [integral_finset_sum _ (fun j _ => hInt j)] at h
    have hEach (j : Fin (N+1)) : (∫ ω, (J j).indicator (fun _ => (1 : ℝ)) ω ∂ P) = P.real (J j) := integral_indicator_one (hJ j)
    have hEnd : (∫ ω, F.indicator (fun _ => (1 : ℝ)) ω ∂ P) = P.real F := integral_indicator_one hF
    simpa only [hEach,hEnd] using h
  calc
    _ ≤ ∑ j : Fin (N+1), P.real (E j) := (measureReal_mono hCover).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ j : Fin (N+1), 2*P.real (J j) := Finset.sum_le_sum (fun j _ => hFactor j)
    _ = 2*(∑ j : Fin (N+1), P.real (J j)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by norm_num)

end KacSecondMomentLimitSet
