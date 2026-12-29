import KacLimitSet2611.GaussianZeroFiniteness

/-! A measurable common-event repair of the analytic Gaussian version. On a
measurable null exceptional set the path is the constant one. Thus every path is
analytic and nontrivial, and the original process is preserved simultaneously
at all real parameters on one probability-one event. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace KacLimitSet2611

theorem gaussianRegularEvent_exists : ∃ s : Set (ℕ → ℝ),
    s ∈ ae gaussianCoefficientMeasure ∧ MeasurableSet s ∧
    ∀ ω ∈ s, AnalyticOnNhd ℝ (fun u => gaussianAnalyticProcess u ω) univ ∧
      gaussianAnalyticProcess 0 ω ≠ 0 :=
  (gaussianAnalyticProcess_analytic_ae.and (gaussianAnalyticProcess_ne_zero_ae 0)).exists_measurable_mem

noncomputable def gaussianRegularEvent : Set (ℕ → ℝ) := gaussianRegularEvent_exists.choose

theorem gaussianRegularEvent_ae : gaussianRegularEvent ∈ ae gaussianCoefficientMeasure :=
  gaussianRegularEvent_exists.choose_spec.1

theorem measurableSet_gaussianRegularEvent : MeasurableSet gaussianRegularEvent :=
  gaussianRegularEvent_exists.choose_spec.2.1

theorem gaussianRegularEvent_spec (ω : ℕ → ℝ) (hω : ω ∈ gaussianRegularEvent) :
    AnalyticOnNhd ℝ (fun u => gaussianAnalyticProcess u ω) univ ∧
      gaussianAnalyticProcess 0 ω ≠ 0 :=
  gaussianRegularEvent_exists.choose_spec.2.2 ω hω

noncomputable def gaussianRegularProcess (u : ℝ) (ω : ℕ → ℝ) : ℝ := by
  classical
  exact if ω ∈ gaussianRegularEvent then gaussianAnalyticProcess u ω else 1

theorem gaussianRegularProcess_ae_path :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ u : ℝ,
      gaussianRegularProcess u ω = gaussianAnalyticProcess u ω := by
  filter_upwards [gaussianRegularEvent_ae] with ω hω
  exact fun u => if_pos hω

theorem measurable_gaussianRegularProcess (u : ℝ) : Measurable (gaussianRegularProcess u) := by
  classical
  exact Measurable.ite measurableSet_gaussianRegularEvent
    (measurable_gaussianAnalyticProcess u) measurable_const

theorem measurable_gaussianRegularProcess_joint :
    Measurable (fun p : ℝ × (ℕ → ℝ) => gaussianRegularProcess p.1 p.2) := by
  classical
  exact Measurable.ite (measurableSet_gaussianRegularEvent.preimage measurable_snd)
    measurable_gaussianAnalyticProcess_joint measurable_const

theorem gaussianRegularProcess_analytic (ω : ℕ → ℝ) :
    AnalyticOnNhd ℝ (fun u => gaussianRegularProcess u ω) univ := by
  classical
  by_cases hω : ω ∈ gaussianRegularEvent
  · simpa only [gaussianRegularProcess, if_pos hω] using (gaussianRegularEvent_spec ω hω).1
  · simpa only [gaussianRegularProcess, if_neg hω] using
      (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : ℝ => (1 : ℝ)) univ)

theorem gaussianRegularProcess_continuous (ω : ℕ → ℝ) :
    Continuous (fun u => gaussianRegularProcess u ω) :=
  (gaussianRegularProcess_analytic ω).continuous

theorem gaussianRegularProcess_zero_ne (ω : ℕ → ℝ) : gaussianRegularProcess 0 ω ≠ 0 := by
  classical
  by_cases hω : ω ∈ gaussianRegularEvent
  · simpa only [gaussianRegularProcess, if_pos hω] using (gaussianRegularEvent_spec ω hω).2
  · simp only [gaussianRegularProcess, if_neg hω, ne_eq, one_ne_zero, not_false_eq_true]

theorem gaussianRegularProcess_compact_zeros_finite (ω : ℕ → ℝ)
    (K : Set ℝ) (hK : IsCompact K) :
    (K ∩ {u | gaussianRegularProcess u ω = 0}).Finite :=
  analytic_finite_zeroSet_compact _ (gaussianRegularProcess_analytic ω)
    (gaussianRegularProcess_zero_ne ω) K hK

theorem gaussianRegularProcess_isGaussian :
    IsGaussianProcess gaussianRegularProcess gaussianCoefficientMeasure :=
  gaussianAnalyticProcess_isGaussian.congr
    (fun u => gaussianRegularProcess_ae_path.mono (fun _ h => (h u).symm))

theorem gaussianRegularProcess_standardLaw (u : ℝ) :
    HasLaw (gaussianRegularProcess u) (gaussianReal 0 1) gaussianCoefficientMeasure :=
  (gaussianAnalyticProcess_standardLaw u).congr
    (gaussianRegularProcess_ae_path.mono (fun _ h => h u))

end KacLimitSet2611
