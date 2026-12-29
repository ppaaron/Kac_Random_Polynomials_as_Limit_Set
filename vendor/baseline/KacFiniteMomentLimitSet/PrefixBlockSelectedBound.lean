import KacFiniteMomentLimitSet.TwoEventExponentialIntersection
import KacFiniteMomentLimitSet.GroupedCoefficientBlockBound
import KacFiniteMomentLimitSet.GeometricBlockWeights
import KacFiniteMomentLimitSet.PhysicalDyadicBlocks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1800000 in
theorem prefix_block_selected_intersection_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (S : Finset (Bool × ℕ)) (h : S → ℝ) (d : S → ℕ) (N : ℕ)
    {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hh : ∀ r, 0 ≤ h r)
    (E : S → Set Ω)
    (hPrefix : ∀ W : Finset S, μ.real (⋂ r ∈ W, E r) ≤
      Real.exp (-(2 * A * ∑ r ∈ W, h r)))
    (C : ∀ r : S, Fin (d r) → ∀ k : ℕ, Set (physicalDyadicBlock k → ℝ))
    (hC : ∀ r q k, MeasurableSet (C r q k))
    (hTail : ∀ (r : S) (q : Fin (d r)) (k : Fin N),
      μ.real ((fun ω (i : physicalDyadicBlock k) => ξ i ω) ⁻¹' C r q k) ≤
        Real.exp (-((2 * A) * ((h r + 1 + |(k.val : ℝ) - (r.val.2 : ℝ)|) /
          geometricBlockWeight b r.val.2 k))))
    (u : (r : S) → Option (Fin (d r) × Fin N)) :
    let Event := fun (r : S) (v : Option (Fin (d r) × Fin N)) =>
      match v with
      | none => E r
      | some v => (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2
    let cost := fun (r : S) (v : Option (Fin (d r) × Fin N)) =>
      match v with
      | none => h r
      | some v => h r + 1 + |(v.2.val : ℝ) - (r.val.2 : ℝ)|
    μ.real (⋂ r : S, Event r (u r)) ≤ ∏ r : S, Real.exp (-(A * cost r (u r))) := by
  classical
  dsimp only
  let W := (Finset.univ : Finset S).filter (fun r => u r = none)
  let R := (Finset.univ : Finset S).filter (fun r => u r ≠ none)
  let f (r : S) : ℕ := match u r with | none => 0 | some v => v.2.val
  let B (r : S) (k : ℕ) : Set (physicalDyadicBlock k → ℝ) :=
    match u r with | none => Set.univ | some v => C r v.1 k
  let p (r : S) (k : ℕ) := geometricBlockWeight b r.val.2 k
  let x (r : S) (k : ℕ) := h r + 1 + |(k : ℝ) - (r.val.2 : ℝ)|
  have hB (r : S) (k : ℕ) : MeasurableSet (B r k) := by
    cases hu : u r with
    | none => simp only [B, hu]; exact MeasurableSet.univ
    | some v => simpa only [B, hu] using hC r v.1 k
  have hColumn (k : ℕ) : (∑ r ∈ R.filter (fun r => f r = k), p r k) ≤ 1 := by
    have hFull : (∑ r : S, p r k) ≤ 1 / 4 := by
      rw [Finset.sum_coe_sort S (fun r : Bool × ℕ => geometricBlockWeight b r.2 k)]
      exact geometricBlockWeight_signed_column_sum hb S k
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (geometricBlockWeight_pos hb _ _).le)).trans (hFull.trans (by norm_num))
  have hIndividual (r : S) (hr : r ∈ R) :
      μ.real ((fun ω (i : physicalDyadicBlock (f r)) => ξ i ω) ⁻¹' B r (f r)) ≤
        Real.exp (-((2 * A) * (x r (f r) / p r (f r)))) := by
    have hne := (Finset.mem_filter.mp hr).2
    cases hu : u r with
    | none => exact (hne hu).elim
    | some v =>
      have hf : f r = v.2.val := by simp only [f, hu]
      rw [hf]
      simpa only [B, hu, x, p] using hTail r v.1 v.2
  have hGrouped := grouped_coefficient_block_intersection_bound ξ hξ hm physicalDyadicBlock
    physicalDyadicBlock_disjoint R f B hB p x (mul_nonneg (by norm_num) hA)
    (fun r _ => geometricBlockWeight_pos hb r.val.2 (f r))
    (fun r _ => by dsimp only [x]; have hr := hh r; positivity) hColumn hIndividual
  let P := ⋂ r ∈ W, E r
  let Q := ⋂ r ∈ R, (fun ω (i : physicalDyadicBlock (f r)) => ξ i ω) ⁻¹' B r (f r)
  have hMixed := measureReal_inter_le_exp_half_sum P Q hA (hPrefix W) hGrouped
  have hEvent : (⋂ r : S, match u r with
      | none => E r
      | some v => (fun ω (i : physicalDyadicBlock v.2) => ξ i ω) ⁻¹' C r v.1 v.2) = P ∩ Q := by
    ext ω
    simp only [P, Q, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hω
      constructor
      · intro r hr
        have hu := (Finset.mem_filter.mp hr).2
        simpa only [hu] using hω r
      · intro r hr
        have hne := (Finset.mem_filter.mp hr).2
        cases hu : u r with
        | none => exact (hne hu).elim
        | some v =>
          have hf : f r = v.2.val := by simp only [f, hu]
          rw [hf]
          simpa only [B, hu] using hω r
    · rintro ⟨hP, hQ⟩ r
      cases hu : u r with
      | none => simpa only [hu] using hP r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      | some v =>
        have hr : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu]⟩
        have hf : f r = v.2.val := by simp only [f, hu]
        have hqr := hQ r hr
        rw [hf] at hqr
        simpa only [B, hu] using hqr
  have hCost : (∑ r : S, match u r with
      | none => h r
      | some v => h r + 1 + |(v.2.val : ℝ) - (r.val.2 : ℝ)|) =
      (∑ r ∈ W, h r) + ∑ r ∈ R, x r (f r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (fun r => u r = none)]
    congr 1
    · apply Finset.sum_congr rfl
      intro r hr
      simp only [(Finset.mem_filter.mp hr).2]
    · apply Finset.sum_congr rfl
      intro r hr
      have hne := (Finset.mem_filter.mp hr).2
      cases hu : u r with
      | none => exact (hne hu).elim
      | some v => simp only [hu, x, f]
  rw [hEvent]
  refine hMixed.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hCost]

end KacFiniteMomentLimitSet
