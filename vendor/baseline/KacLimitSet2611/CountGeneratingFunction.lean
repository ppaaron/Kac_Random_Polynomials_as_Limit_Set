import KacLimitSet2611.GaussianGridGeneratingFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Complex probability generating functions for measurable counts with
finite exponential moments and their finite-grid approximations. -/
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal Polynomial

namespace KacLimitSet2611

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def countPgf (μ : Measure Ω) (N : Ω → ℕ) (z : ℂ) : ℂ :=
  ∫ ω, z^(N ω) ∂μ

theorem integrable_countPgf_integrand {μ : Measure Ω} {N : Ω → ℕ}
    (hN : Measurable N) (hE : ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ*(N ω:ℝ))) μ)
    (z : ℂ) : Integrable (fun ω => z^(N ω)) μ := by
  let r := max 1 ‖z‖
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  refine (hE (Real.log r)).mono'
    ((Measurable.of_discrete : Measurable (fun n : ℕ => z^n)).comp hN).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro ω
  rw [norm_pow, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

private theorem measure_map_count_real_singleton {μ : Measure Ω} {N : Ω → ℕ}
    (hN : Measurable N) (n : ℕ) : (μ.map N).real {n} = μ.real {ω | N ω = n} :=
  map_measureReal_apply hN (measurableSet_singleton n)

theorem countPgf_eq_tsum {μ : Measure Ω} {N : Ω → ℕ} (hN : Measurable N) {z : ℂ}
    (hE : Integrable (fun ω => z^(N ω)) μ) :
    countPgf μ N z = ∑' n, (μ.real {ω | N ω = n}:ℂ)*z^n := by
  have hF : AEStronglyMeasurable (fun n : ℕ => z^n) (μ.map N) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hf := (integrable_map_measure hF hN.aemeasurable).mpr hE
  rw [countPgf, ← integral_map hN.aemeasurable hF, integral_countable hf]
  simp only [measure_map_count_real_singleton hN]
  rfl

theorem countPgf_entire {μ : Measure Ω} [IsFiniteMeasure μ] {N : Ω → ℕ}
    (hN : Measurable N) (hE : ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ*(N ω:ℝ))) μ) :
    AnalyticOnNhd ℂ (countPgf μ N) Set.univ := by
  let c (n : ℕ) := (μ.real {ω | N ω = n}:ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : countPgf μ N = p.sum := by
    funext z
    rw [countPgf_eq_tsum hN (integrable_countPgf_integrand hN hE z)]
    simpa only [p,c,smul_eq_mul] using (FormalMultilinearSeries.ofScalars_sum_eq c z).symm
  have hrad (r : NNReal) : (r:ENNReal) ≤ p.radius := by
    let ν := μ.map N
    haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ N
    let f (n : ℕ) := (r:ℝ)^(n:ℕ)
    have hi : Integrable (fun ω => f (N ω)) μ := by
      have h := (integrable_countPgf_integrand hN hE (r:ℝ)).norm
      simpa only [f,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg] using h
    have hI : Integrable f ν := (integrable_map_measure
      Measurable.of_discrete.aestronglyMeasurable hN.aemeasurable).mpr hi
    rw [← Measure.sum_smul_dirac ν] at hI
    have h := (integrable_sum_dirac_iff (fun n : ℕ => measure_ne_top ν {n})).mp hI
    change Summable (fun n : ℕ => ν.real {n}*‖f n‖) at h
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa only [p,c,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,abs_of_nonneg (pow_nonneg r.coe_nonneg _),
      measure_map_count_real_singleton hN,f,ν,mul_comm] using h
  rw [hp]
  intro z _
  let r : NNReal := ‖z‖₊+1
  have hr : (0:ENNReal) < r := by positivity
  apply (p.hasFPowerSeriesOnBall (hr.trans_le (hrad r))).analyticAt_of_mem
  apply lt_of_lt_of_le _ (hrad r)
  change edist z 0 < (r:ENNReal)
  rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (show ‖z‖ < (r:ℝ) by dsimp [r]; norm_num)

theorem countPgf_exp_eq_mgf (μ : Measure Ω) (N : Ω → ℕ) (θ : ℝ) :
    countPgf μ N (Real.exp θ) = (mgf (fun ω => (N ω:ℝ)) μ θ : ℂ) := by
  rw [countPgf, mgf, ← integral_complex_ofReal]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  change (Real.exp θ:ℂ)^(N ω) = (Real.exp (θ*(N ω:ℝ)):ℂ)
  rw [mul_comm, Real.exp_nat_mul, Complex.ofReal_pow]

theorem countPgf_entire_of_bounded {μ : Measure Ω} [IsFiniteMeasure μ] {N : Ω → ℕ}
    (hN : Measurable N) {K : ℕ} (hK : ∀ ω, N ω ≤ K) :
    AnalyticOnNhd ℂ (countPgf μ N) Set.univ := by
  apply countPgf_entire hN
  intro θ
  apply (integrable_const (Real.exp (|θ| * (K:ℝ)))).mono'
    (((Measurable.of_discrete : Measurable (fun n : ℕ => (n:ℝ))).comp hN).const_mul θ).exp.aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |θ| * (N ω:ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hK ω)) (abs_nonneg _)

theorem gaussianGridSignCount_le_cells (a b : ℝ) (m : ℕ) (ω : ℕ → ℝ) :
    gaussianGridSignCount a b m ω ≤ m+1 := by
  unfold gaussianGridSignCount
  calc
    _ ≤ ∑ _ ∈ Finset.range (m+1), (1:ℕ) :=
      Finset.sum_le_sum (fun j _ => by split <;> omega)
    _ = _ := by simp

theorem gaussianGridSignCount_pgf_entire (a b : ℝ) (m : ℕ) :
    AnalyticOnNhd ℂ (countPgf gaussianCoefficientMeasure (gaussianGridSignCount a b m)) Set.univ :=
  countPgf_entire_of_bounded (measurable_gaussianGridSignCount a b m) (gaussianGridSignCount_le_cells a b m)

theorem gaussianZeroCount_pgf_entire (L : ℝ) :
    AnalyticOnNhd ℂ (countPgf gaussianCoefficientMeasure (gaussianIntervalZeroCount 0 L)) Set.univ :=
  countPgf_entire (measurable_gaussianIntervalZeroCount _ _) (integrable_exp_gaussianZeroCount L)

theorem tendsto_gaussianGrid_countPgf {L : ℝ} (hL : 0 < L) (z : ℂ) :
    Tendsto (fun m => countPgf gaussianCoefficientMeasure (gaussianGridSignCount 0 L m) z) atTop
      (𝓝 (countPgf gaussianCoefficientMeasure (gaussianIntervalZeroCount 0 L) z)) := by
  let r := max 1 ‖z‖
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  unfold countPgf
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω => Real.exp (Real.log r * gaussianZeroCount L ω))
  · apply Eventually.of_forall
    intro m
    exact ((Measurable.of_discrete : Measurable (fun n : ℕ => z^n)).comp
      (measurable_gaussianGridSignCount 0 L m)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro m
    filter_upwards [gaussianGridSignCount_le_zeroCount_ae hL.le] with ω hω
    change ‖z^(gaussianGridSignCount 0 L m ω)‖ ≤
      Real.exp (Real.log r*(gaussianIntervalZeroCount 0 L ω:ℝ))
    rw [norm_pow, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖z‖) _).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖z‖) (hω m))
  · exact integrable_exp_gaussianZeroCount L (Real.log r)
  · filter_upwards [gaussianGridSignCount_eventually_eq_ae hL] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with m hm
    rw [hm]

end KacLimitSet2611
