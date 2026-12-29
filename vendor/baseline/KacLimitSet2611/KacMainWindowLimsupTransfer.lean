import KacLimitSet2611.KacSignedMainComparison
import KacLimitSet2611.TwoSignedWindowCounts
import KacLimitSet2611.KacLimsupTransfer
import KacLimitSet2611.NonzeroCoefficients

/-! Combine both signs of the main-window comparison and discharge that
hypothesis in the general-coefficient exterior and whole-line transfer. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_kacReciprocal_mainWindow_count_comparison_of_logarithmic_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0)
    {β : ℝ} (hβ₀ : (3:ℝ)/4 < β) (hβ₁ : β < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (kacReciprocalMainCount (ξ ω) n (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n):ℝ) /
        Real.log (n:ℝ) -
      (gaussianDegreeExteriorZeroCount n (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n) (g ω):ℝ) /
        Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hP {σ : ℝ} (hσ : σ≠0) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))) n≠0 := by
    filter_upwards [hξ] with ω ⟨j,hj⟩
    exact (eventually_ge_atTop j).mono (fun _ h => kacPolynomial_signedReverse_ne_zero h hj hσ)
  have hpos := ae_kacReciprocal_signed_mainWindow_count_comparison ξ g hg hc
    (show |(1:ℝ)|=1 by norm_num) hβ₀ hβ₁ (hP (by norm_num : (1:ℝ)≠0))
  have hneg := ae_kacReciprocal_signed_mainWindow_count_comparison ξ g hg hc
    (show |(-1:ℝ)|=1 by norm_num) hβ₀ hβ₁ (hP (by norm_num : (-1:ℝ)≠0))
  have hposPath := hg.quasiMeasurePreserving.ae
    (ae_gaussianSignedDegreeRow_regularProcess (show |(1:ℝ)|=1 by norm_num))
  have hnegPath := hg.quasiMeasurePreserving.ae
    (ae_gaussianSignedDegreeRow_regularProcess (show |(-1:ℝ)|=1 by norm_num))
  filter_upwards [hξ,hpos,hneg,hposPath,hnegPath] with ω ⟨j,hj⟩ hω₁ hω₂ hp hn
  let a := kacMainWindowStart β
  let b := gaussianFiniteCoreEndpoint
  have hGauss (n : ℕ) (ha : 0 < a n) :
      gaussianDegreeExteriorZeroCount n (a n) (b n) (g ω) =
        gaussianIntervalZeroCount (a n) (b n) (gaussianSignedDegreeRow 1 n (g ω)) +
        gaussianIntervalZeroCount (a n) (b n) (gaussianSignedDegreeRow (-1) n (g ω)) := by
    have hp' (t : ℝ) : gaussianRegularProcess t (gaussianSignedDegreeRow 1 n (g ω)) =
        gaussianDegreeProcess (n:ℤ) t (g ω) := by simpa only [one_mul] using hp n t
    have hn' (t : ℝ) : gaussianRegularProcess t (gaussianSignedDegreeRow (-1) n (g ω)) =
        gaussianDegreeProcess (n:ℤ) (-t) (g ω) := by simpa only [neg_one_mul] using hn n t
    have hfinP := gaussianIntervalZeroCount_finite (a n) (b n) (gaussianSignedDegreeRow 1 n (g ω))
    have hfinN := gaussianIntervalZeroCount_finite (a n) (b n) (gaussianSignedDegreeRow (-1) n (g ω))
    simp only [hp'] at hfinP
    simp only [hn'] at hfinN
    simpa only [gaussianDegreeExteriorZeroCount,gaussianIntervalZeroCount,hp',hn'] using
      ncard_zeroSet_two_signed_intervals ha hfinP hfinN
  have hadd := hω₁.add hω₂
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [eventually_ge_atTop j,
    (tendsto_kacMainWindowStart_atTop (by linarith only [hβ₀])).eventually (eventually_gt_atTop 0)]
    with n hnj han
  change _ = (kacReciprocalMainCount (ξ ω) n (a n) (b n):ℝ)/Real.log (n:ℝ) -
    (gaussianDegreeExteriorZeroCount n (a n) (b n) (g ω):ℝ)/Real.log (n:ℝ)
  rw [kacReciprocalMainCount_eq_signed_counts hnj hj han,hGauss n han]
  simp only [Nat.cast_add]
  ring

theorem iidKac_limsup_eq_of_logarithmic_coupling_and_origin_inner
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ)
    (hξ : MeasurePreserving ξ μ (iidCoefficientMeasure ν))
    (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hsecond : (∫ x : ℝ, x^2 ∂ν)=1)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    {β : ℝ} (hβ₀ : (3:ℝ)/4 < β) (hβ₁ : β < 1)
    (horigin : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (kacReciprocalOriginCount (ξ ω) n (kacMainWindowStart β n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0))
    (hinner : ∀ᵐ ω ∂μ, Tendsto (normalizedRootCount (ξ ω) (Icc (-1:ℝ) 1)) atTop (𝓝 (1/Real.pi))) :
    ∀ᵐ η ∂iidCoefficientMeasure ν,
      limsup (normalizedRootCount η {x | 1 < |x|}) atTop=kacCriticalLevel ∧
      limsup (normalizedRootCount η univ) atTop=1/Real.pi+kacCriticalLevel := by
  have hsec : (∫ η, (η 0)^2 ∂iidCoefficientMeasure ν)=1 := by
    have hm : AEStronglyMeasurable (fun x : ℝ => x^2) ν := (continuous_pow 2).aestronglyMeasurable
    exact ((iidCoefficient_hasLaw ν 0).integral_comp hm).trans hsecond
  have hx := ae_exists_nonzero_of_iid (μ := iidCoefficientMeasure ν)
    (fun j => measurable_pi_apply j) (iidCoefficient_independent ν)
    (fun j => (iidCoefficient_hasLaw ν j).identDistrib (iidCoefficient_hasLaw ν 0))
    (measure_nonzero_ne_zero_of_integral_sq_eq_one hsec)
  have hwindow : ∀ᶠ n : ℕ in atTop, 0 < kacMainWindowStart β n ∧
      kacMainWindowStart β n < gaussianFiniteCoreEndpoint n :=
    eventually_kacMainWindowStart_lt_coreEndpoint hβ₁
  exact iidKac_limsup_eq_of_gaussian_comparison ξ g hξ hg hc (kacMainWindowStart β) hwindow
    (tendsto_kacMainWindowStart_div_log hβ₁) horigin
    (ae_kacReciprocal_mainWindow_count_comparison_of_logarithmic_coupling ξ g hg hc
      (hξ.quasiMeasurePreserving.ae hx) hβ₀ hβ₁) hinner

end KacLimitSet2611
