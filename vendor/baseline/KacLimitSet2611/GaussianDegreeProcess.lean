import KacLimitSet2611.GaussianStationaryCounts
import KacLimitSet2611.GaussianZeroSeriesBridge

/-! The degree-indexed Gaussian family from one bilateral coefficient sample. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace KacLimitSet2611

noncomputable def gaussianBilateralMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)

theorem gaussianBilateralMeasure_probability : IsProbabilityMeasure gaussianBilateralMeasure := by
  unfold gaussianBilateralMeasure
  infer_instance

attribute [instance] gaussianBilateralMeasure_probability

def gaussianBackwardCoefficients (n : ℤ) (ω : ℤ → ℝ) (j : ℕ) : ℝ :=
  ω (n - (j : ℤ))

theorem measurable_gaussianBackwardCoefficients (n : ℤ) :
    Measurable (gaussianBackwardCoefficients n) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (n - (j : ℤ)))

theorem gaussianBackwardCoefficients_map (n : ℤ) :
    gaussianBilateralMeasure.map (gaussianBackwardCoefficients n) = gaussianCoefficientMeasure := by
  have hind : iIndepFun (fun (k : ℤ) (ω : ℤ → ℝ) => ω k) gaussianBilateralMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℤ => gaussianReal 0 1)
      (X := fun _ : ℤ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have he : Function.Injective (fun j : ℕ => n - (j : ℤ)) := by
    intro i j h
    change n - (i : ℤ) = n - (j : ℤ) at h
    omega
  have hid := hind.precomp he
  have hlaw (j : ℕ) :
      gaussianBilateralMeasure.map (fun ω : ℤ → ℝ => ω (n-(j : ℤ))) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : ℤ => gaussianReal 0 1) (n - (j : ℤ))
  simpa only [gaussianBackwardCoefficients, gaussianCoefficientMeasure, hlaw] using
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j : ℕ => measurable_pi_apply (n-(j : ℤ)))).mp hid

noncomputable def gaussianDegreeProcess (n : ℤ) (t : ℝ) (ω : ℤ → ℝ) : ℝ :=
  gaussianRegularProcess t (gaussianBackwardCoefficients n ω)

theorem gaussianDegreeProcess_eq_series_ae :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ n : ℤ, ∀ t : ℝ,
      gaussianDegreeProcess n t ω =
        (Real.cosh t)⁻¹ * gaussianPowerSeries (gaussianBackwardCoefficients n ω) (Real.tanh t) := by
  apply ae_all_iff.mpr
  intro n
  have h : ∀ᵐ η ∂gaussianBilateralMeasure.map (gaussianBackwardCoefficients n), ∀ t : ℝ,
      gaussianRegularProcess t η =
        (Real.cosh t)⁻¹ * gaussianPowerSeries η (Real.tanh t) := by
    rw [gaussianBackwardCoefficients_map]
    exact gaussianRegularProcess_powerSeries_ae
  exact ae_of_ae_map (measurable_gaussianBackwardCoefficients n).aemeasurable h

noncomputable def gaussianDegreeIntervalZeroCount (n : ℤ) (a b : ℝ) (ω : ℤ → ℝ) : ℕ :=
  gaussianIntervalZeroCount a b (gaussianBackwardCoefficients n ω)

theorem measurable_gaussianDegreeIntervalZeroCount (n : ℤ) (a b : ℝ) :
    Measurable (gaussianDegreeIntervalZeroCount n a b) :=
  (measurable_gaussianIntervalZeroCount a b).comp (measurable_gaussianBackwardCoefficients n)

theorem gaussianDegreeIntervalZeroCount_map_eq_length (n : ℤ) {a b : ℝ} (hab : a < b) :
    gaussianBilateralMeasure.map (gaussianDegreeIntervalZeroCount n a b) =
      gaussianCoefficientMeasure.map (gaussianIntervalZeroCount 0 (b-a)) := by
  change gaussianBilateralMeasure.map (gaussianIntervalZeroCount a b ∘ gaussianBackwardCoefficients n) = _
  rw [← Measure.map_map (measurable_gaussianIntervalZeroCount a b)
    (measurable_gaussianBackwardCoefficients n), gaussianBackwardCoefficients_map]
  exact gaussianIntervalZeroCount_map_eq_length hab

noncomputable def gaussianDegreeExteriorZeroCount (n : ℤ) (a b : ℝ) (ω : ℤ → ℝ) : ℕ :=
  {t | t ∈ Icc (-b) (-a) ∪ Icc a b ∧ gaussianDegreeProcess n t ω = 0}.ncard

theorem gaussianDegreeExteriorZeroCount_le_interval (n : ℤ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ω : ℤ → ℝ) :
    gaussianDegreeExteriorZeroCount n a b ω ≤ gaussianDegreeIntervalZeroCount n (-b) b ω := by
  apply ncard_le_ncard _ (gaussianIntervalZeroCount_finite (-b) b (gaussianBackwardCoefficients n ω))
  intro t ht
  rcases ht.1 with hneg | hpos
  · exact ⟨⟨hneg.1, hneg.2.trans ((neg_nonpos.mpr ha).trans (ha.trans hab))⟩, ht.2⟩
  · exact ⟨⟨(neg_nonpos.mpr (ha.trans (hpos.1.trans hpos.2))).trans (ha.trans hpos.1), hpos.2⟩, ht.2⟩

end KacLimitSet2611
