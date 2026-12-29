import KacFiniteMomentLimitSet.PrefixBlockSelectedBound
import KacFiniteMomentLimitSet.PrefixBlockLabelWeights
import KacLimitSet2611.FiniteLabelProbabilityAggregation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem prefix_block_union_joint_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (S : Finset (Bool × ℕ)) (h : S → ℝ) (d : S → ℕ) (N : ℕ)
    {b A Λ : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hh : ∀ r, 0 ≤ h r)
    (E : S → Set Ω)
    (hPrefix : ∀ W : Finset S, μ.real (⋂ r ∈ W, E r) ≤ Real.exp (-(2 * A * ∑ r ∈ W, h r)))
    (C : ∀ r : S, Fin (d r) → ∀ k : ℕ, Set (physicalDyadicBlock k → ℝ))
    (hC : ∀ r q k, MeasurableSet (C r q k))
    (hTail : ∀ (r : S) (q : Fin (d r)) (k : Fin N),
      μ.real ((fun ω (i : physicalDyadicBlock k) => ξ i ω) ⁻¹' C r q k) ≤
        Real.exp (-((2 * A) * ((h r + 1 + |(k.val : ℝ) - (r.val.2 : ℝ)|) /
          geometricBlockWeight b r.val.2 k))))
    (hWeight : ∀ r : S, (∑ v : Option (Fin (d r) × Fin N),
      Real.exp (-(A * prefixBlockLabelCost (h r) r.val.2 v))) ≤ Real.exp (-(Λ * h r))) :
    μ.real (⋂ r : S, E r ∪ ⋃ v : Fin (d r) × Fin N,
      (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2) ≤
        Real.exp (-(Λ * ∑ r : S, h r)) := by
  let Event (r : S) : Option (Fin (d r) × Fin N) → Set Ω
    | none => E r
    | some v => (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2
  let w (r : S) (v : Option (Fin (d r) × Fin N)) :=
    Real.exp (-(A * prefixBlockLabelCost (h r) r.val.2 v))
  have hFixed (u : (r : S) → Option (Fin (d r) × Fin N)) :
      μ.real (⋂ r : S, Event r (u r)) ≤ ∏ r : S, w r (u r) := by
    have H := prefix_block_selected_intersection_bound ξ hξ hm S h d N hb hA hh E hPrefix C hC hTail u
    dsimp only at H
    dsimp only [Event]
    refine H.trans_eq ?_
    apply Finset.prod_congr rfl
    intro r _
    cases hu : u r <;> simp only [hu, w, prefixBlockLabelCost]
  have hEvent : (⋂ r : S, E r ∪ ⋃ v : Fin (d r) × Fin N,
      (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2) =
      ⋂ r : S, ⋃ v : Option (Fin (d r) × Fin N), Event r v := by
    congr 1
    funext r
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (he | ⟨v, hv⟩)
      · exact ⟨none, he⟩
      · exact ⟨some v, hv⟩
    · rintro ⟨v, hv⟩
      cases v with
      | none => exact Or.inl hv
      | some v => exact Or.inr ⟨v, hv⟩
  rw [hEvent]
  refine (measureReal_iInter_iUnion_le_prod_sum_of_selected_bound Event w hFixed).trans ?_
  calc
    _ ≤ ∏ r : S, Real.exp (-(Λ * h r)) := Finset.prod_le_prod
      (fun r _ => Finset.sum_nonneg (fun v _ => (Real.exp_pos _).le)) (fun r _ => hWeight r)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]

end KacFiniteMomentLimitSet
