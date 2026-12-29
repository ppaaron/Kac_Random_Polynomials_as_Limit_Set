import KacLimitSet2611.KacSupportSampling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators ENNReal

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1800000 in
theorem independent_selected_support_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (A : Finset ℕ) (T : Finset ℕ → Finset ℕ) (hT : ∀ S ⊆ A, T S ⊆ S)
    {U B : Set ℝ} (hU : MeasurableSet U) (hB : MeasurableSet B) (hBU : B ⊆ U)
    {q : ℝ≥0∞} (hq : q ≤ 1)
    (hRatio : ∀ j ∈ A, P (X j ⁻¹' B) ≤ q * P (X j ⁻¹' U)) (k : ℕ) :
    P (⋃ S ∈ A.powerset.filter (fun S => k ≤ (T S).card),
      ⋂ j ∈ A, X j ⁻¹' (if j ∈ T S then B else if j ∈ S then U else Uᶜ)) ≤ q ^ k := by
  classical
  let u (S : Finset ℕ) (j : ℕ) : Set ℝ := if j ∈ S then U else Uᶜ
  let t (S : Finset ℕ) (j : ℕ) : Set ℝ := if j ∈ T S then B else u S j
  let F (S : Finset ℕ) : Set Ω := ⋂ j ∈ A, X j ⁻¹' u S j
  let E (S : Finset ℕ) : Set Ω := ⋂ j ∈ A, X j ⁻¹' t S j
  let V := A.powerset
  let V' := V.filter (fun S => k ≤ (T S).card)
  change P (⋃ S ∈ V', E S) ≤ q ^ k
  have hu (S : Finset ℕ) (j : ℕ) : MeasurableSet (u S j) := by
    dsimp only [u]
    split_ifs
    · exact hU
    · exact hU.compl
  have ht (S : Finset ℕ) (j : ℕ) : MeasurableSet (t S j) := by
    dsimp only [t]
    split_ifs
    · exact hB
    · exact hu S j
  have hF (S : Finset ℕ) : MeasurableSet (F S) := MeasurableSet.iInter
    (fun j => MeasurableSet.iInter (fun _ => (hu S j).preimage (hX j)))
  have hBound (S : Finset ℕ) (hS : S ⊆ A) : P (E S) ≤ q ^ (T S).card * P (F S) := by
    have hOne (j : ℕ) (hj : j ∈ A) :
        P (X j ⁻¹' t S j) ≤ (if j ∈ T S then q else 1) * P (X j ⁻¹' u S j) := by
      by_cases h : j ∈ T S
      · simpa only [t, if_pos h, u, if_pos (hT S hS h)] using hRatio j hj
      · simp only [t, if_neg h, one_mul, le_refl]
    have hFilter : A.filter (fun j => j ∈ T S) = T S := by
      ext j
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hS (hT S hS h), h⟩⟩
    calc
      _ = ∏ j ∈ A, P (X j ⁻¹' t S j) := hInd.measure_inter_preimage_eq_mul A (fun j _ => ht S j)
      _ ≤ ∏ j ∈ A, (if j ∈ T S then q else 1) * P (X j ⁻¹' u S j) :=
        Finset.prod_le_prod' hOne
      _ = q ^ (T S).card * P (F S) := by
        rw [Finset.prod_mul_distrib, ← hInd.measure_inter_preimage_eq_mul A (fun j _ => hu S j),
          ← Finset.prod_filter, hFilter, Finset.prod_const]
  have hDisjoint : Set.PairwiseDisjoint (↑V : Set (Finset ℕ)) F := by
    intro S hS W hW hSW
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωS hωW
    have hSA := Finset.mem_powerset.mp hS
    have hWA := Finset.mem_powerset.mp hW
    have hIff (Z : Finset ℕ) (hω : ω ∈ F Z) (j : ℕ) (hj : j ∈ A) : j ∈ Z ↔ X j ω ∈ U := by
      have h := Set.mem_iInter.mp (Set.mem_iInter.mp hω j) hj
      by_cases hz : j ∈ Z
      · simp only [Set.mem_preimage, u, if_pos hz] at h
        exact iff_of_true hz h
      · simp only [Set.mem_preimage, u, if_neg hz, Set.mem_compl_iff] at h
        exact iff_of_false hz h
    apply hSW
    ext j
    by_cases hj : j ∈ A
    · exact (hIff S hωS j hj).trans (hIff W hωW j hj).symm
    · exact iff_of_false (fun h => hj (hSA h)) (fun h => hj (hWA h))
  calc
    _ ≤ ∑ S ∈ V', P (E S) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ V', q ^ k * P (F S) := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hSV, hCount⟩ := Finset.mem_filter.mp hS
      exact (hBound S (Finset.mem_powerset.mp hSV)).trans
        (mul_le_mul_left (pow_le_pow_of_le_one (zero_le q) hq hCount) _)
    _ = q ^ k * (∑ S ∈ V', P (F S)) := (Finset.mul_sum _ _ _).symm
    _ ≤ q ^ k * (∑ S ∈ V, P (F S)) :=
      mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
    _ ≤ q ^ k := by
      rw [← measure_biUnion_finset hDisjoint (fun S _ => hF S)]
      exact mul_le_of_le_one_right' (prob_le_one)

end KacFiniteMomentLimitSet
