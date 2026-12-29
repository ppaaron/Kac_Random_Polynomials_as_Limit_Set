import KacFiniteMomentLimitSet.LinearJetIndependentSection
import KacLimitSet2611.OrderedPrefixProbabilityProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1200000 in
theorem measureReal_iInter_prefix_linearJets_le_prod
    {Ω ι : Type*} [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i))
    (R : Finset ι) (lo hi : ι → ℕ) (hlo : ∀ r ∈ R, lo r ≤ hi r)
    (hOrder : ∀ r ∈ R, ∀ s ∈ R, r < s → hi r ≤ lo s)
    (d : ι → ℕ) (b : ∀ r, Fin (d r) → ℕ → ℝ) (a : ∀ r, Fin (d r) → ℝ)
    (ε C : ι → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hTail : ∀ r ∈ R, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |linearCoefficientJet (b r) (Finset.Ico (lo r) (hi r))
        (fun i => ξ i ω) j - z j| ≤ ε r} ≤ C r) :
    μ.real (⋂ r ∈ R, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r)
      (Finset.range (hi r)) (fun i => ξ i ω) j - a r j| ≤ ε r}) ≤ ∏ r ∈ R, C r := by
  let B (r : ι) := Finset.range (hi r)
  let V (r : ι) (x : B r → ℝ) (j : Fin (d r)) := ∑ i : B r, b r j i * x i
  let E (r : ι) : Set (B r → ℝ) := {x | ∀ j, |V r x j - a r j| ≤ ε r}
  have hE (r : ι) : MeasurableSet (E r) := by
    have he : E r = ⋂ j : Fin (d r), {x : B r → ℝ | |V r x j - a r j| ≤ ε r} := by
      ext x
      simp only [E, Set.mem_iInter, Set.mem_setOf_eq]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_le _ measurable_const
    have hV : Measurable (fun x : B r → ℝ => V r x j) := by dsimp only [V]; fun_prop
    exact (hV.sub_const (a r j)).abs
  have he (r : ι) : (fun ω (i : B r) => ξ i ω) ⁻¹' E r =
      {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r) (B r) (fun i => ξ i ω) j - a r j| ≤ ε r} := by
    ext ω
    have hEval (j : Fin (d r)) : V r (fun i : B r => ξ i ω) j =
        linearCoefficientJet (b r) (B r) (fun i => ξ i ω) j :=
      Finset.sum_coe_sort (B r) (fun i => b r j i * ξ i ω)
    simp only [Set.mem_preimage, Set.mem_setOf_eq, E, hEval]
  have hEq : (⋂ r ∈ R, {ω | ∀ j : Fin (d r), |linearCoefficientJet (b r) (B r)
      (fun i => ξ i ω) j - a r j| ≤ ε r}) = ⋂ r ∈ R, (fun ω (i : B r) => ξ i ω) ⁻¹' E r := by
    simp_rw [he]
  rw [hEq]
  apply measureReal_iInter_prefix_events_le_prod ξ R lo hi E hE C hC hOrder
  intro r hr A hA
  let B₀ := Finset.range (lo r)
  let D₀ := Finset.Ico (lo r) (hi r)
  have hDisjoint : Disjoint B₀ D₀ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    exact (not_lt_of_ge (Finset.mem_Ico.mp hi₁).1) (Finset.mem_range.mp hi₀)
  have hUnion : B₀ ∪ D₀ = B r := by
    ext i
    simp only [B₀, D₀, B, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have h := hlo r hr
    omega
  have hSection := measureReal_linearJet_inter_le_of_disjoint_section hξ hm B₀ D₀ hDisjoint
    (b r) (ε r) (C r) (hC r) A hA (hTail r hr) (a r)
  rw [hUnion] at hSection
  rw [he]
  exact hSection

end KacFiniteMomentLimitSet
