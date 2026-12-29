import KacFiniteMomentLimitSet.CappedFillOutlierData

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace KacFiniteMomentLimitSet

theorem measurable_finite_filter_card {Ω ι : Type*} [MeasurableSpace Ω]
    (D : Finset ι) (p : ι → Ω → Prop) (hp : ∀ i ∈ D, MeasurableSet {ω | p i ω}) :
    Measurable (fun ω => (D.filter (fun i => p i ω)).card) := by
  have hEq : (fun ω => (D.filter (fun i => p i ω)).card) =
      fun ω => ∑ i ∈ D, if p i ω then (1 : ℕ) else 0 := by
    funext ω
    simp only [Finset.sum_boole, Nat.cast_id]
  rw [hEq]
  exact Finset.measurable_sum D (fun i hi => Measurable.ite (hp i hi) measurable_const measurable_const)

noncomputable def shallowDataFilter (L : ℝ) (n h : ℕ) (t : ℝ) (a : ℕ → ℝ) : Finset ℕ :=
  localHighKernelFilter (finiteOutlierIndices (outlierThreshold L) n a)
    (fun i => logarithmicOutlierCost L i (a i)) t (h : ℝ)

theorem measurable_finiteOutlierIndices_card (τ : ℕ → ℝ) (n : ℕ) :
    Measurable (fun a : ℕ → ℝ => (finiteOutlierIndices τ n a).card) := by
  apply measurable_finite_filter_card
  intro i _
  exact measurableSet_lt measurable_const (measurable_pi_apply i).abs

theorem measurable_shallowDataFilter_card (L : ℝ) (n h : ℕ) (t : ℝ) :
    Measurable (fun a : ℕ → ℝ => (shallowDataFilter L n h t a).card) := by
  have hEq : (fun a : ℕ → ℝ => (shallowDataFilter L n h t a).card) =
      fun a => ((Finset.range (n + 1)).filter (fun i =>
        outlierThreshold L i < |a i| ∧
        ((h : ℝ) / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / (h : ℝ))|) ≤
          logarithmicOutlierCost L i (a i))).card := by
    funext a
    simp only [shallowDataFilter, localHighKernelFilter, finiteOutlierIndices, Finset.filter_filter]
  rw [hEq]
  have hm := measurable_finite_filter_card (Finset.range (n + 1))
    (fun i (a : ℕ → ℝ) => outlierThreshold L i < |a i| ∧
      ((h : ℝ) / 8) * (1 + |Real.log (t * ((i : ℝ) + 1) / (h : ℝ))|) ≤ logarithmicOutlierCost L i (a i))
    (fun i _ => (measurableSet_lt measurable_const (measurable_pi_apply i).abs).inter
      (measurableSet_le measurable_const ((measurable_outlierCost _ _).comp (measurable_pi_apply i))))
  convert hm using 1
  funext a
  congr 1
  ext i
  simp only [Finset.mem_filter]

noncomputable def frozenShallowGoodSet (L W T ε : ℝ) (S : Finset (Bool × ℕ))
    (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) : Set (ℕ → ℝ) :=
  ⋂ s ∈ S, {a |
    (∑ i ∈ Finset.range (n s + 1), logarithmicOutlierCost L i (a i)) ≤ W * T ∧
      2 * (finiteOutlierIndices (outlierThreshold L) (n s) a).card + 8 ≤ ⌊(t s)⁻¹⌋₊ ∧
      ((shallowDataFilter L (n s) (h s) (t s) a).card : ℝ) * Real.log (Real.exp 1 + (h s : ℝ)) ≤ ε * (h s : ℝ)}

theorem frozenShallowGoodSet_measurable (L W T ε : ℝ) (S : Finset (Bool × ℕ))
    (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) : MeasurableSet (frozenShallowGoodSet L W T ε S n h t) := by
  apply Finset.measurableSet_biInter
  intro s _
  have hBudget : Measurable (fun a : ℕ → ℝ => ∑ i ∈ Finset.range (n s + 1), logarithmicOutlierCost L i (a i)) :=
    Finset.measurable_sum _ (fun i _ => (measurable_outlierCost _ _).comp (measurable_pi_apply i))
  have hJ := measurable_finiteOutlierIndices_card (outlierThreshold L) (n s)
  have hE := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_shallowDataFilter_card L (n s) (h s) (t s))
  exact (measurableSet_le hBudget measurable_const).inter
    ((measurableSet_le ((hJ.const_mul 2).add_const 8) measurable_const).inter
      (measurableSet_le (hE.mul_const _) measurable_const))

theorem frozenShallowGoodSet_filling_invariant
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (L W T ε : ℝ)
    (hMass : ∀ i, ν (truncationSet (outlierThreshold L i)) ≠ 0)
    (S : Finset (Bool × ℕ)) (n h : Bool × ℕ → ℕ) (t : Bool × ℕ → ℝ) :
    ∀ᵐ z ∂cappedRowMeasure ν (outlierThreshold L),
      cappedFilledRow (outlierThreshold L) z ∈ frozenShallowGoodSet L W T ε S n h t ↔
        z.1 ∈ frozenShallowGoodSet L W T ε S n h t := by
  filter_upwards [capped_fill_logarithmic_outlier_data_preserved L hMass] with z hz
  have hCost (i : ℕ) := congrFun hz.1 i
  have hE (s : Bool × ℕ) : shallowDataFilter L (n s) (h s) (t s) (cappedFilledRow (outlierThreshold L) z) =
      shallowDataFilter L (n s) (h s) (t s) z.1 := by
    unfold shallowDataFilter
    rw [hz.2 (n s), hz.1]
  simp only [frozenShallowGoodSet, Set.mem_iInter, Set.mem_setOf_eq, hCost, hz.2, hE]

end KacFiniteMomentLimitSet
