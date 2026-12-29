import KacLimitSet2611.GaussianCoefficientL2
import KacLimitSet2611.GaussianL2Closure
import KacLimitSet2611.GaussianFiniteLinear
import KacLimitSet2611.GaussianSeriesPointwise

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Filter Finset
open scoped BigOperators Topology RealInnerProductSpace

namespace KacFiniteMomentLimitSet

noncomputable def gaussianWeightedSeriesL2 (a : ℕ → ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  ∑' n, a n • gaussianCoefficientL2 n

theorem gaussianWeightedSeriesL2_summable {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    Summable (fun n => a n • gaussianCoefficientL2 n) := by
  apply ha.of_norm_bounded
  intro n
  rw [norm_smul, Real.norm_eq_abs, gaussianCoefficientL2_orthonormal.norm_eq_one, mul_one]

theorem gaussianWeightedSeriesL2_hasGaussianLaw {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    HasGaussianLaw (gaussianWeightedSeriesL2 a) gaussianCoefficientMeasure :=
  gaussianL2_limit (fun N => gaussianL2_range_sum gaussianCoefficientL2 gaussianCoefficientL2_gaussian
    gaussianCoefficientL2_independent a N) (gaussianWeightedSeriesL2_summable ha).hasSum.tendsto_sum_nat

theorem gaussianWeightedSeriesL2_coordinate_inner {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (j : ℕ) :
    ⟪gaussianCoefficientL2 j, gaussianWeightedSeriesL2 a⟫ = a j := by
  unfold gaussianWeightedSeriesL2
  change (innerSL ℝ (gaussianCoefficientL2 j)) (∑' n, a n • gaussianCoefficientL2 n) = a j
  rw [(innerSL ℝ (gaussianCoefficientL2 j)).map_tsum (gaussianWeightedSeriesL2_summable ha)]
  simp only [innerSL_apply_apply, real_inner_smul_right, gaussianCoefficientL2_inner]
  rw [tsum_eq_single j (fun n hn => by rw [if_neg (Ne.symm hn), mul_zero]), if_pos rfl, mul_one]

theorem gaussianWeightedSeriesL2_inner_coordinate {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) (j : ℕ) :
    ⟪gaussianWeightedSeriesL2 a, gaussianCoefficientL2 j⟫ = a j := by
  rw [real_inner_comm, gaussianWeightedSeriesL2_coordinate_inner ha]

theorem gaussianWeightedSeriesL2_inner {a b : ℕ → ℝ}
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|)) :
    ⟪gaussianWeightedSeriesL2 a, gaussianWeightedSeriesL2 b⟫ = ∑' n, a n * b n := by
  calc
    _ = ⟪gaussianWeightedSeriesL2 b, gaussianWeightedSeriesL2 a⟫ := real_inner_comm _ _
    _ = ∑' n, ⟪gaussianWeightedSeriesL2 b, a n • gaussianCoefficientL2 n⟫ :=
      (innerSL ℝ (gaussianWeightedSeriesL2 b)).map_tsum (gaussianWeightedSeriesL2_summable ha)
    _ = _ := by
      apply tsum_congr
      intro n
      rw [real_inner_smul_right, gaussianWeightedSeriesL2_inner_coordinate hb]

theorem gaussianWeightedSeriesL2_mean {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    (∫ ω, gaussianWeightedSeriesL2 a ω ∂gaussianCoefficientMeasure) = 0 := by
  have hPartial (N : ℕ) : (∫ ω, (∑ n ∈ range N, a n • gaussianCoefficientL2 n : Lp ℝ 2 gaussianCoefficientMeasure) ω
      ∂gaussianCoefficientMeasure) = 0 := by
    rw [l2_integral_eq_inner_one, inner_sum]
    apply sum_eq_zero
    intro n _
    rw [real_inner_smul_right, ← l2_integral_eq_inner_one, gaussianCoefficientL2_mean, mul_zero]
  have h := (continuous_l2_integral (μ := gaussianCoefficientMeasure)).tendsto (gaussianWeightedSeriesL2 a) |>.comp
    (gaussianWeightedSeriesL2_summable ha).hasSum.tendsto_sum_nat
  change Tendsto (fun N : ℕ => ∫ ω, (∑ n ∈ range N, a n • gaussianCoefficientL2 n : Lp ℝ 2 gaussianCoefficientMeasure) ω
    ∂gaussianCoefficientMeasure) atTop (𝓝 (∫ ω, gaussianWeightedSeriesL2 a ω ∂gaussianCoefficientMeasure)) at h
  simp_rw [hPartial] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem gaussianWeightedSeriesL2_covariance {a b : ℕ → ℝ}
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |b n|)) :
    covariance (gaussianWeightedSeriesL2 a) (gaussianWeightedSeriesL2 b) gaussianCoefficientMeasure =
      ∑' n, a n * b n := by
  rw [l2_covariance_eq, gaussianWeightedSeriesL2_inner ha hb, gaussianWeightedSeriesL2_mean ha,
    zero_mul, sub_zero]

theorem gaussianWeightedSeriesL2_variance {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    variance (gaussianWeightedSeriesL2 a) gaussianCoefficientMeasure = ∑' n, a n ^ 2 := by
  rw [l2_variance_eq, gaussianWeightedSeriesL2_inner ha ha, gaussianWeightedSeriesL2_mean ha, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  simp only [pow_two]

theorem gaussianWeightedSeriesL2_partial_ae (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range N, a n • gaussianCoefficientL2 n : Lp ℝ 2 gaussianCoefficientMeasure) =ᵐ[gaussianCoefficientMeasure]
      fun ω => ∑ n ∈ range N, a n * ω n := by
  filter_upwards [l2_weighted_finset_sum_ae (range N) a gaussianCoefficientL2,
    ae_all_iff.mpr gaussianCoefficientL2_ae] with ω hω hCoordinates
  simpa only [hCoordinates, gaussianCoefficient] using hω

theorem gaussianWeightedSeriesL2_ae_hasSum {a : ℕ → ℝ} (ha : Summable (fun n => |a n|)) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, HasSum (fun n => a n * ω n) (gaussianWeightedSeriesL2 a ω) := by
  have hIntegral : Summable (fun n => ∫ ω, ‖a n * gaussianCoefficient n ω‖ ∂gaussianCoefficientMeasure) := by
    have h := ha.mul_right (∫ x : ℝ, ‖x‖ ∂gaussianReal 0 1)
    have hOne (n : ℕ) : (∫ ω, ‖a n * gaussianCoefficient n ω‖ ∂gaussianCoefficientMeasure) =
        |a n| * (∫ x : ℝ, ‖x‖ ∂gaussianReal 0 1) := by
      simp_rw [norm_mul]
      rw [integral_const_mul, gaussianCoefficient_integral_norm, Real.norm_eq_abs]
    simpa only [hOne] using h
  have hAbsolute := ae_summable_norm_of_integral_norm (fun n ω => a n * gaussianCoefficient n ω)
    (fun n => (gaussianCoefficient_gaussian n).integrable.const_mul (a n)) hIntegral
  obtain ⟨s, hs, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp (gaussianWeightedSeriesL2_summable ha).hasSum.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [hAbsolute, hAE, ae_all_iff.mpr (gaussianWeightedSeriesL2_partial_ae a)] with ω hAbsolute hLimit hPartial
  have hSum := hAbsolute.of_norm.hasSum
  have hTendsto : Tendsto (fun k => ∑ n ∈ range (s k), a n * ω n) atTop (𝓝 (gaussianWeightedSeriesL2 a ω)) := by
    simpa only [hPartial] using hLimit
  have hEq := tendsto_nhds_unique (hSum.tendsto_sum_nat.comp hs.tendsto_atTop) hTendsto
  exact hEq ▸ hSum

end KacFiniteMomentLimitSet
