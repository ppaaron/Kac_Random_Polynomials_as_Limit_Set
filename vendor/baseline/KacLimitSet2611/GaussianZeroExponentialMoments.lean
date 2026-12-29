import KacLimitSet2611.GaussianZeroTail
import KacLimitSet2611.GaussianZeroLaplace

/-! The actual Gaussian zero count has finite exponential moments for every real tilt
at every fixed finite interval length. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

theorem integrable_exp_gaussianZeroCount (L θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * gaussianZeroCount L ω)) gaussianCoefficientMeasure := by
  by_cases hθ : θ ≤ 0
  · exact integrable_exp_gaussianZeroCount_nonpos L θ hθ
  let b := θ+1
  have hb : 0 < b := by dsimp [b]; linarith
  obtain ⟨C, hC, htail⟩ := gaussianIntervalZeroCount_exponential_tail L b hb
  let N := gaussianIntervalZeroCount 0 L
  let s := fun n : ℕ => {ω | n ≤ N ω}
  let w := fun n : ℕ => ENNReal.ofReal (Real.exp (θ*(n : ℝ)))
  let F := fun n : ℕ => (s n).indicator (fun _ => w n)
  have hms (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_le measurable_const (measurable_gaussianIntervalZeroCount 0 L)
  have hm (n : ℕ) : AEMeasurable (F n) gaussianCoefficientMeasure :=
    (measurable_const.indicator (hms n)).aemeasurable
  have hmajor (ω : ℕ → ℝ) :
      ENNReal.ofReal (Real.exp (θ*gaussianZeroCount L ω)) ≤ ∑' n, F n ω := by
    have hN : ω ∈ s (N ω) := by
      change N ω ≤ N ω
      exact le_rfl
    have he : F (N ω) ω = ENNReal.ofReal (Real.exp (θ * gaussianZeroCount L ω)) :=
      indicator_of_mem hN _
    rw [← he]
    exact ENNReal.le_tsum (N ω)
  let q := Real.exp (θ-b)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by dsimp [b]; linarith)
  have hbound (n : ℕ) :
      w n * gaussianCoefficientMeasure (s n) ≤ ENNReal.ofReal (C*q^n) := by
    have h : w n * gaussianCoefficientMeasure (s n) ≤
        w n * ENNReal.ofReal (C * Real.exp (-b*(n : ℝ))) :=
      mul_le_mul' le_rfl (htail n)
    refine h.trans_eq ?_
    dsimp only [w, q]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine ⟨(measurable_exp_gaussianZeroCount L θ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  calc
    _ ≤ ∫⁻ ω, (∑' n, F n ω) ∂gaussianCoefficientMeasure := lintegral_mono hmajor
    _ = ∑' n, w n * gaussianCoefficientMeasure (s n) := by
      rw [lintegral_tsum hm]
      exact tsum_congr (fun n => lintegral_indicator_const (hms n) _)
    _ ≤ ∑' n, ENNReal.ofReal (C*q^n) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (∑' n, C*q^n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hq hq1).mul_left C)]
    _ < ∞ := ENNReal.ofReal_lt_top

theorem gaussianZeroCount_mgf_pos (L θ : ℝ) :
    0 < mgf (gaussianZeroCount L) gaussianCoefficientMeasure θ :=
  mgf_pos (integrable_exp_gaussianZeroCount L θ)

theorem integrable_exp_gaussianPowerSeriesZeroCount (L θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * ({x | x ∈ Icc 0 (Real.tanh L) ∧
      gaussianPowerSeries ω x = 0}.ncard : ℝ))) gaussianCoefficientMeasure := by
  apply (integrable_exp_gaussianZeroCount L θ).congr
  filter_upwards [gaussianIntervalZeroCount_ae_powerSeries] with ω hω
  simp only [gaussianZeroCount, hω 0 L, Real.tanh_zero]

end KacLimitSet2611
