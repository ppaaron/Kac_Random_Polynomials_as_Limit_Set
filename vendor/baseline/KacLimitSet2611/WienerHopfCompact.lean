import KacLimitSet2611.WienerHopfNuclear

/-! Compactness of the actual integral operator, proved by norm approximation.
The approximating operators are explicit finite sums of positive rank-one maps. -/

open MeasureTheory Filter Finset InnerProductSpace
open scoped Topology

namespace KacLimitSet2611

theorem whRankOneTerm_isPositive (L : ℝ) (n : ℕ) : (whRankOneTerm L n).IsPositive :=
  (isPositive_rankOne_self (whFeatureL2 L n)).smul_of_nonneg (by positivity)

theorem whFeatureSection_isPositive (L : ℝ) (N : ℕ) : (whFeatureSection L N).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun n _ => whRankOneTerm_isPositive L n)

theorem whRankOneTerm_isCompact (L : ℝ) (n : ℕ) : IsCompactOperator (whRankOneTerm L n) := by
  have hc := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (whFeatureL2 L n))
  have hh := hc.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (whFeatureL2 L n))
  exact hh.smul (1/Real.pi)

theorem whFeatureSection_isCompact (L : ℝ) (N : ℕ) : IsCompactOperator (whFeatureSection L N) := by
  induction N with
  | zero => simpa only [whFeatureSection, sum_range_zero] using
      (isCompactOperator_zero (M₁ := Lp ℝ 2 (whWindowMeasure L))
        (M₂ := Lp ℝ 2 (whWindowMeasure L)))
  | succ N ih =>
      simpa only [whFeatureSection, sum_range_succ, ContinuousLinearMap.coe_add]
        using ih.add (whRankOneTerm_isCompact L N)

theorem whFeatureSection_range_finiteDimensional (L : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (whFeatureSection L N).toLinearMap) := by
  let V := Submodule.span ℝ (Set.range (fun i : Fin N => whFeatureL2 L i))
  letI : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro x ⟨f, rfl⟩
  change whFeatureSection L N f ∈ V
  simp only [whFeatureSection, ContinuousLinearMap.sum_apply, whRankOneTerm,
    ContinuousLinearMap.smul_apply, rankOne_apply]
  apply Submodule.sum_mem
  intro n hn
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨n, mem_range.mp hn⟩, rfl⟩

/-- The genuine interval integral operator is compact on its infinite-dimensional L2 space. -/
theorem whOperator_isCompact (L : ℝ) : IsCompactOperator (whOperator L) :=
  isCompactOperator_of_tendsto (tendsto_whFeatureSection L)
    (Eventually.of_forall (whFeatureSection_isCompact L))

end KacLimitSet2611
