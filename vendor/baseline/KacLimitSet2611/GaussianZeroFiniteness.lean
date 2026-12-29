import KacLimitSet2611.GaussianAnalyticProcess

/-! Almost-sure nontriviality and finiteness of distinct zeros in every compact
interval of the concrete analytic Gaussian process. Measurability of a zero-count
random variable and its generating-function identity are separate obligations. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem analytic_finite_zeroSet_compact (f : ℝ → ℝ)
    (hf : AnalyticOnNhd ℝ f univ) (h0 : f 0 ≠ 0) (K : Set ℝ) (hK : IsCompact K) :
    (K ∩ {x | f x = 0}).Finite := by
  have hd : {x | f x ≠ 0} ∈ codiscrete ℝ := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact False.elim (h0 (h (mem_univ 0)))
    · exact h
  have hz : IsDiscrete {x | f x = 0} := by
    simpa only [Set.compl_setOf, not_not] using (mem_codiscrete'.mp hd).2
  exact (hK.inter_right (isClosed_eq hf.continuous continuous_const)).finite
    (hz.mono inter_subset_right)

theorem gaussianAnalyticProcess_ne_zero_ae (u : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, gaussianAnalyticProcess u ω ≠ 0 := by
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have h : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    rw [ae_iff]
    simp
  exact ((gaussianAnalyticProcess_standardLaw u).ae_iff (by fun_prop)).mpr h

theorem gaussianAnalyticProcess_nontrivial_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ¬ (∀ u : ℝ, gaussianAnalyticProcess u ω = 0) := by
  filter_upwards [gaussianAnalyticProcess_ne_zero_ae 0] with ω hω
  exact fun h => hω (h 0)

theorem gaussianAnalyticProcess_compact_zeros_finite_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ K : Set ℝ, IsCompact K →
      (K ∩ {u | gaussianAnalyticProcess u ω = 0}).Finite := by
  filter_upwards [gaussianAnalyticProcess_analytic_ae, gaussianAnalyticProcess_ne_zero_ae 0]
    with ω ha h0
  intro K hK
  exact analytic_finite_zeroSet_compact _ ha h0 K hK

theorem gaussianAnalyticProcess_interval_zeros_finite_ae :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ a b : ℝ,
      {u | u ∈ Icc a b ∧ gaussianAnalyticProcess u ω = 0}.Finite := by
  filter_upwards [gaussianAnalyticProcess_compact_zeros_finite_ae] with ω hω
  exact fun a b => hω (Icc a b) isCompact_Icc

end KacLimitSet2611
