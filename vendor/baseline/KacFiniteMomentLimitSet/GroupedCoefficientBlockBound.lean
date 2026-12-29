import KacFiniteMomentLimitSet.WeightedIntersectionBound
import KacFiniteMomentLimitSet.DisjointCoefficientBlockEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem grouped_coefficient_block_intersection_bound
    {Ω ι κ : Type*} [MeasurableSpace Ω] [DecidableEq κ] [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (D : κ → Finset ℕ) (hD : ∀ r s, r ≠ s → Disjoint (D r) (D s))
    (S : Finset ι) (f : ι → κ) (C : ∀ r : ι, ∀ k : κ, Set (D k → ℝ))
    (hC : ∀ r k, MeasurableSet (C r k)) (p x : ι → κ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ r ∈ S, 0 < p r (f r)) (hx : ∀ r ∈ S, 0 ≤ x r (f r))
    (hColumn : ∀ k, (∑ r ∈ S.filter (fun r => f r = k), p r k) ≤ 1)
    (hTail : ∀ r ∈ S, μ.real ((fun ω (i : D (f r)) => ξ i ω) ⁻¹' C r (f r)) ≤
      Real.exp (-(A * (x r (f r) / p r (f r))))) :
    μ.real (⋂ r ∈ S, (fun ω (i : D (f r)) => ξ i ω) ⁻¹' C r (f r)) ≤
      Real.exp (-(A * ∑ r ∈ S, x r (f r))) := by
  classical
  let K := S.image f
  let R (k : κ) := S.filter (fun r => f r = k)
  let E (k : κ) : Set (D k → ℝ) := ⋂ r ∈ R k, C r k
  have hE (k : κ) : MeasurableSet (E k) := MeasurableSet.iInter (fun r =>
    MeasurableSet.iInter (fun _ => hC r k))
  have hGrouped : (⋂ r ∈ S, (fun ω (i : D (f r)) => ξ i ω) ⁻¹' C r (f r)) =
      ⋂ k ∈ K, (fun ω (i : D k) => ξ i ω) ⁻¹' E k := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, E]
    constructor
    · intro h k _ r hr
      obtain ⟨hrS, hrK⟩ := Finset.mem_filter.mp hr
      subst k
      exact h r hrS
    · intro h r hr
      have hk : f r ∈ K := Finset.mem_image_of_mem f hr
      exact h (f r) hk r (Finset.mem_filter.mpr ⟨hr, rfl⟩)
  have hGroupBound (k : κ) : μ.real ((fun ω (i : D k) => ξ i ω) ⁻¹' E k) ≤
      Real.exp (-(A * ∑ r ∈ R k, x r k)) := by
    have hEq : (fun ω (i : D k) => ξ i ω) ⁻¹' E k =
        ⋂ r ∈ R k, (fun ω (i : D k) => ξ i ω) ⁻¹' C r k := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, E]
    rw [hEq]
    apply measureReal_intersection_le_exp_of_weighted_bounds (R k)
      (fun r => (fun ω (i : D k) => ξ i ω) ⁻¹' C r k) (fun r => p r k) (fun r => x r k) hA
    · intro r hr
      obtain ⟨hrS, hrK⟩ := Finset.mem_filter.mp hr
      subst k
      exact hp r hrS
    · exact hColumn k
    · apply Finset.sum_nonneg
      intro r hr
      obtain ⟨hrS, hrK⟩ := Finset.mem_filter.mp hr
      subst k
      exact hx r hrS
    · intro r hr
      obtain ⟨hrS, hrK⟩ := Finset.mem_filter.mp hr
      subst k
      exact hTail r hrS
  have hSum : (∑ k ∈ K, ∑ r ∈ R k, x r k) = ∑ r ∈ S, x r (f r) := by
    dsimp only [R]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.sum_eq_single (f r)]
    · simp
    · intro k _ hk
      exact if_neg (fun h => hk h.symm)
    · intro hk
      exact (hk (Finset.mem_image_of_mem f hr)).elim
  rw [hGrouped, measureReal_intersection_disjoint_coefficient_blocks ξ hξ hm D hD E hE K]
  calc
    _ ≤ ∏ k ∈ K, Real.exp (-(A * ∑ r ∈ R k, x r k)) :=
      Finset.prod_le_prod (fun _ _ => measureReal_nonneg) (fun k _ => hGroupBound k)
    _ = Real.exp (-(A * ∑ k ∈ K, ∑ r ∈ R k, x r k)) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ = _ := by rw [hSum]

end KacFiniteMomentLimitSet
