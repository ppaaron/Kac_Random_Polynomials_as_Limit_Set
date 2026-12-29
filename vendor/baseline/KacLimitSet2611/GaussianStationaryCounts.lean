import KacLimitSet2611.GaussianRegressionLaw
import KacLimitSet2611.GaussianSignGrid

/-! The stationary path law and the law of the actual zero count on a translated interval. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem gaussianRegularProcess_mean (u : ℝ) :
    (∫ ω, gaussianRegularProcess u ω ∂gaussianCoefficientMeasure) = 0 :=
  (integral_congr_ae (gaussianSechL2_ae_regular u)).symm.trans (gaussianSechProcess_mean u)

theorem gaussianRegularProcess_map_translate (c : ℝ) :
    gaussianCoefficientMeasure.map (fun ω t => gaussianRegularProcess (t+c) ω) =
      gaussianCoefficientMeasure.map (fun ω t => gaussianRegularProcess t ω) := by
  apply gaussian_process_map_eq_of_mean_covariance
    (gaussianRegularProcess_isGaussian.comp_right (fun t => t+c)) gaussianRegularProcess_isGaussian
    (fun t => measurable_gaussianRegularProcess (t+c)) measurable_gaussianRegularProcess
  · intro t
    simp only [Function.comp_apply, gaussianRegularProcess_mean]
  · intro s t
    simp only [Function.comp_apply, gaussianRegularProcess_covariance, sechCovariance,
      add_sub_add_right_eq_sub]

noncomputable def pathGridSignCount (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) : ℕ :=
  ∑ j ∈ Finset.range (m+1),
    if f (gaussianGridPoint a b m j) * f (gaussianGridPoint a b m (j+1)) < 0 then 1 else 0

theorem measurable_pathGridSignCount (a b : ℝ) (m : ℕ) :
    Measurable (pathGridSignCount a b m) := by
  unfold pathGridSignCount
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite
    (measurableSet_lt
      ((measurable_pi_apply (gaussianGridPoint a b m j)).mul
        (measurable_pi_apply (gaussianGridPoint a b m (j+1)))) measurable_const)
    measurable_const measurable_const

noncomputable def pathGridZeroCount (a b : ℝ) (f : ℝ → ℝ) : ℕ :=
  limUnder atTop (fun m => pathGridSignCount a b m f)

theorem measurable_pathGridZeroCount (a b : ℝ) :
    Measurable (pathGridZeroCount a b) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro m
  exact (measurable_pathGridSignCount a b m).stronglyMeasurable

theorem pathGridZeroCount_eq_gaussianIntervalZeroCount_ae {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      pathGridZeroCount a b (fun t => gaussianRegularProcess t ω) = gaussianIntervalZeroCount a b ω := by
  filter_upwards [gaussianGridSignCount_eventually_eq_ae hab] with ω hω
  exact (tendsto_const_nhds.congr' (hω.mono (fun _ he => he.symm))).limUnder_eq

theorem gaussianGridPoint_translate (a b c : ℝ) (m j : ℕ) :
    gaussianGridPoint (a+c) (b+c) m j = gaussianGridPoint a b m j + c := by
  simp only [gaussianGridPoint, gaussianGridStep, add_sub_add_right_eq_sub]
  ring

theorem pathGridZeroCount_translate (a b c : ℝ) (f : ℝ → ℝ) :
    pathGridZeroCount (a+c) (b+c) f = pathGridZeroCount a b (fun t => f (t+c)) := by
  simp only [pathGridZeroCount, pathGridSignCount, gaussianGridPoint_translate]

theorem gaussianIntervalZeroCount_map_translate {a b : ℝ} (hab : a < b) (c : ℝ) :
    gaussianCoefficientMeasure.map (gaussianIntervalZeroCount (a+c) (b+c)) =
      gaussianCoefficientMeasure.map (gaussianIntervalZeroCount a b) := by
  let P (ω : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess t ω
  let Q (ω : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess (t+c) ω
  have hP : Measurable P := measurable_pi_lambda _ measurable_gaussianRegularProcess
  have hQ : Measurable Q := measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (t+c))
  have he : (fun ω => pathGridZeroCount (a+c) (b+c) (P ω)) = pathGridZeroCount a b ∘ Q :=
    funext (fun ω => pathGridZeroCount_translate a b c (P ω))
  have hcount : (fun ω => pathGridZeroCount (a+c) (b+c) (P ω)) =ᵐ[gaussianCoefficientMeasure]
      gaussianIntervalZeroCount (a+c) (b+c) := pathGridZeroCount_eq_gaussianIntervalZeroCount_ae
        (by linarith)
  calc
    _ = gaussianCoefficientMeasure.map (fun ω => pathGridZeroCount (a+c) (b+c) (P ω)) :=
      Measure.map_congr hcount.symm
    _ = gaussianCoefficientMeasure.map (pathGridZeroCount a b ∘ Q) := by rw [he]
    _ = gaussianCoefficientMeasure.map (pathGridZeroCount a b ∘ P) := by
      rw [← Measure.map_map (measurable_pathGridZeroCount a b) hQ,
        ← Measure.map_map (measurable_pathGridZeroCount a b) hP]
      exact congrArg (Measure.map (pathGridZeroCount a b)) (gaussianRegularProcess_map_translate c)
    _ = _ := Measure.map_congr (pathGridZeroCount_eq_gaussianIntervalZeroCount_ae hab)

theorem gaussianIntervalZeroCount_map_eq_length {a b : ℝ} (hab : a < b) :
    gaussianCoefficientMeasure.map (gaussianIntervalZeroCount a b) =
      gaussianCoefficientMeasure.map (gaussianIntervalZeroCount 0 (b-a)) := by
  have h := gaussianIntervalZeroCount_map_translate (a := 0) (b := b-a) (sub_pos.mpr hab) a
  simpa only [zero_add, sub_add_cancel] using h

end KacLimitSet2611
