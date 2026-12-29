import KacLimitSet2611.GaussianSignGrid
import KacLimitSet2611.GaussianSignProductExpansion
import KacLimitSet2611.GaussianZeroExponentialMoments

/-! The grid sign-change mgf converges to the mgf of the actual zero count.
A grid factor is an affine function of the two endpoint signs. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem gaussianGrid_exp_eq_sign_product {a b : ℝ} (m : ℕ) (θ : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, Real.exp (θ*(gaussianGridSignCount a b m ω : ℝ)) =
      ∏ j ∈ Finset.range (m+1),
        (1-(1-Real.exp θ)/2 + (1-Real.exp θ)/2 *
          (Real.sign (gaussianRegularProcess (gaussianGridPoint a b m j) ω) *
            Real.sign (gaussianRegularProcess (gaussianGridPoint a b m (j+1)) ω))) := by
  filter_upwards [gaussianGrid_no_endpoint_zero_ae a b] with ω hω
  simp only [gaussianGridSignCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  let x := gaussianRegularProcess (gaussianGridPoint a b m j) ω
  let y := gaussianRegularProcess (gaussianGridPoint a b m (j+1)) ω
  have hi := indicator_strictSignChange_eq_sign_product (hω m j) (hω m (j+1))
  change Real.exp (θ*(if x*y < 0 then 1 else 0)) =
    1-(1-Real.exp θ)/2 + (1-Real.exp θ)/2*(Real.sign x*Real.sign y)
  change (if x*y < 0 then (1:ℝ) else 0) = (1-Real.sign x*Real.sign y)/2 at hi
  by_cases h : x*y < 0
  · rw [if_pos h] at hi ⊢
    have hs : Real.sign x*Real.sign y = -1 := by linarith
    rw [mul_one, hs]
    ring
  · rw [if_neg h] at hi ⊢
    have hs : Real.sign x*Real.sign y = 1 := by linarith
    rw [mul_zero, Real.exp_zero, hs]
    ring

theorem tendsto_gaussianGrid_sign_count_mgf {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    Tendsto (fun m => mgf (fun ω => (gaussianGridSignCount 0 L m ω : ℝ))
      gaussianCoefficientMeasure θ) atTop
      (𝓝 (mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ)) := by
  unfold mgf
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω => Real.exp (|θ| * gaussianZeroCount L ω))
  · apply Eventually.of_forall
    intro m
    exact (((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
      (measurable_gaussianGridSignCount 0 L m)).const_mul θ).exp.aestronglyMeasurable
  · apply Eventually.of_forall
    intro m
    filter_upwards [gaussianGridSignCount_le_zeroCount_ae hL.le] with ω hω
    have hc : (gaussianGridSignCount 0 L m ω : ℝ) ≤ gaussianZeroCount L ω := by
      change (gaussianGridSignCount 0 L m ω : ℝ) ≤ (gaussianIntervalZeroCount 0 L ω : ℝ)
      exact_mod_cast hω m
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self θ) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hc (abs_nonneg θ))
  · exact integrable_exp_gaussianZeroCount L (|θ|)
  · filter_upwards [gaussianGridSignCount_eventually_eq_ae hL] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with m hm
    rw [hm]
    rfl

end KacLimitSet2611
