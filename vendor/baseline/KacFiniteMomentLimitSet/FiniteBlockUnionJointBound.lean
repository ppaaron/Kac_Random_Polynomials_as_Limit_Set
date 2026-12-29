import KacFiniteMomentLimitSet.GroupedCoefficientBlockBound
import KacFiniteMomentLimitSet.GeometricBlockWeights
import KacFiniteMomentLimitSet.PhysicalDyadicBlocks
import KacLimitSet2611.FiniteLabelProbabilityAggregation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem finite_block_union_joint_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (S : Finset (Bool × ℕ)) (h : S → ℝ) (d : S → ℕ) (N : ℕ)
    {b A Λ : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hh : ∀ r, 0 ≤ h r)
    (C : ∀ r : S, Fin (d r) → ∀ k : ℕ, Set (physicalDyadicBlock k → ℝ))
    (hC : ∀ r q k, MeasurableSet (C r q k))
    (hTail : ∀ (r : S) (q : Fin (d r)) (k : Fin N),
      μ.real ((fun ω (i : physicalDyadicBlock k) => ξ i ω) ⁻¹' C r q k) ≤
        Real.exp (-(A * ((h r + 1 + |(k.val : ℝ) - (r.val.2 : ℝ)|) /
          geometricBlockWeight b r.val.2 k))))
    (hWeight : ∀ r : S, (∑ v : Fin (d r) × Fin N,
      Real.exp (-(A * (h r + 1 + |(v.2.val : ℝ) - (r.val.2 : ℝ)|)))) ≤ Real.exp (-(Λ * h r))) :
    μ.real (⋂ r : S, ⋃ v : Fin (d r) × Fin N,
      (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2) ≤
      Real.exp (-(Λ * ∑ r : S, h r)) := by
  let E (r : S) (v : Fin (d r) × Fin N) : Set Ω :=
    (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2
  let w (r : S) (v : Fin (d r) × Fin N) :=
    Real.exp (-(A * (h r + 1 + |(v.2.val : ℝ) - (r.val.2 : ℝ)|)))
  have hFixed (v : (r : S) → Fin (d r) × Fin N) : μ.real (⋂ r : S, E r (v r)) ≤ ∏ r : S, w r (v r) := by
    let f (r : S) := (v r).2.val
    let p (r : S) (k : ℕ) := geometricBlockWeight b r.val.2 k
    let x (r : S) (k : ℕ) := h r + 1 + |(k : ℝ) - (r.val.2 : ℝ)|
    have hColumn (k : ℕ) : (∑ r ∈ (Finset.univ : Finset S).filter (fun r => f r = k), p r k) ≤ 1 := by
      have hFull : (∑ r : S, p r k) ≤ 1 / 4 := by
        rw [Finset.sum_coe_sort S (fun r : Bool × ℕ => geometricBlockWeight b r.2 k)]
        exact geometricBlockWeight_signed_column_sum hb S k
      calc
        _ ≤ ∑ r : S, p r k := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => (geometricBlockWeight_pos hb _ _).le)
        _ ≤ 1 / 4 := hFull
        _ ≤ 1 := by norm_num
    have hGrouped := grouped_coefficient_block_intersection_bound ξ hξ hm physicalDyadicBlock
      physicalDyadicBlock_disjoint Finset.univ f (fun r k => C r (v r).1 k) (fun r k => hC r (v r).1 k)
      p x hA (fun r _ => geometricBlockWeight_pos hb r.val.2 (f r))
      (fun r _ => by dsimp only [x]; have h := hh r; positivity) hColumn
      (fun r _ => hTail r (v r).1 (v r).2)
    have hExp : Real.exp (-(A * ∑ r : S, x r (f r))) = ∏ r : S, w r (v r) := by
      rw [← Real.exp_sum]
      congr 1
      dsimp only [w, x, f]
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hExp] at hGrouped
    simpa only [Finset.mem_univ, Set.iInter_true] using hGrouped
  apply (measureReal_iInter_iUnion_le_prod_sum_of_selected_bound E w hFixed).trans
  calc
    _ ≤ ∏ r : S, Real.exp (-(Λ * h r)) := Finset.prod_le_prod
      (fun r _ => Finset.sum_nonneg (fun v _ => (Real.exp_pos _).le)) (fun r _ => hWeight r)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]

end KacFiniteMomentLimitSet
