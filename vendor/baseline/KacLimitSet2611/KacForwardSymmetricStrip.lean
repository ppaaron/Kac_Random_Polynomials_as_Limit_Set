import KacLimitSet2611.KacForwardStripComparison
import KacLimitSet2611.KacSymmetricRootCounts
import KacLimitSet2611.GaussianCoreShiftLaw

/-! Both signs belong to the same Gaussian path. Together the two
integer-strip comparisons contribute at most two roots of discrepancy. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_kacForward_symmetric_integer_strip_count_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ G : Ω → ℕ → ℝ) (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (G ω))
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0) :
    ∀ᵐ ω ∂μ, ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J ≥ A, 0 < J → ∀ K ≥ J,
      (K:ℝ) ≤ gaussianFiniteCoreEndpoint n+1 →
      |(realRootCount (kacPolynomial (ξ ω) n) (kacReciprocalMainWindow (J:ℝ) (K:ℝ)):ℝ)-
        (gaussianSymmetricStripCount (J:ℝ) (K:ℝ) (G ω):ℝ)| ≤ 2 := by
  have hplus : |(1:ℝ)|=1 := by norm_num
  have hminus : |(-1:ℝ)|=1 := by norm_num
  have hp := ae_kacForward_signed_integer_interval_count_comparison ξ G hG hc hξ hplus
  have hn := ae_kacForward_signed_integer_interval_count_comparison ξ G hG hc hξ hminus
  have hGp := hG.quasiMeasurePreserving.ae (ae_gaussianRegularProcess_signed hplus)
  have hGn := hG.quasiMeasurePreserving.ae (ae_gaussianRegularProcess_signed hminus)
  filter_upwards [hp,hn,hGp,hGn,hξ] with ω ⟨P,hP⟩ ⟨N,hN⟩ hGpω hGnω ⟨j₀,hj₀⟩
  refine ⟨max P N,?_⟩
  filter_upwards [hP,hN,eventually_ge_atTop j₀] with n hPω hNω hn₀ J hJ hJ₀ K hK hKn
  let η := ξ ω
  let ωG := G ω
  have hP₀ := kacPolynomial_ne_zero ⟨j₀,hn₀,hj₀⟩
  have hN₀ : kacPolynomial (alternatingKacCoefficients η) n≠0 :=
    kacPolynomial_signed_ne_zero hn₀ hj₀ (by norm_num : (-1:ℝ)≠0)
  have ha : 0 < Real.tanh (J:ℝ) := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono (Nat.cast_pos.mpr hJ₀)
  have hx₁ : signedKacCoefficients 1 η=η := by
    funext k
    simp only [signedKacCoefficients,one_pow,one_mul]
  have hgP (t : ℝ) : gaussianRegularProcess t (signedKacCoefficients 1 ωG)=gaussianRegularProcess t ωG := by
    simpa only [one_mul,ωG] using hGpω t
  have hgN (t : ℝ) : gaussianRegularProcess t (signedKacCoefficients (-1) ωG)=gaussianRegularProcess (-t) ωG := by
    simpa only [neg_one_mul,ωG] using hGnω t
  have hgpos := gaussianIntervalZeroCount_finite (J:ℝ) (K:ℝ) (signedKacCoefficients 1 ωG)
  have hgneg := gaussianIntervalZeroCount_finite (J:ℝ) (K:ℝ) (signedKacCoefficients (-1) ωG)
  simp only [hgP] at hgpos
  simp only [hgN] at hgneg
  have hsplit : gaussianSymmetricStripCount (J:ℝ) (K:ℝ) ωG =
      gaussianIntervalZeroCount (J:ℝ) (K:ℝ) (signedKacCoefficients 1 ωG)+
      gaussianIntervalZeroCount (J:ℝ) (K:ℝ) (signedKacCoefficients (-1) ωG) := by
    simpa only [gaussianSymmetricStripCount,gaussianIntervalZeroCount,hgP,hgN] using
      ncard_zeroSet_two_signed_intervals (Nat.cast_pos.mpr hJ₀) hgpos hgneg
  have h₁ := hPω J ((le_max_left _ _).trans hJ) K hK hKn
  have h₂ := hNω J ((le_max_right _ _).trans hJ) K hK hKn
  change abs (_-((gaussianSymmetricStripCount (J:ℝ) (K:ℝ) ωG):ℝ)) ≤ _
  rw [hsplit,kacReciprocalMainWindow,realRootCount_symmetricIcc_eq_add hP₀ hN₀ ha]
  push_cast
  let a := (realRootCount (kacPolynomial η n) (Icc (Real.tanh (J:ℝ)) (Real.tanh (K:ℝ))):ℝ)
  let b := (realRootCount (kacPolynomial (alternatingKacCoefficients η) n)
    (Icc (Real.tanh (J:ℝ)) (Real.tanh (K:ℝ))):ℝ)
  let c := (gaussianIntervalZeroCount (J:ℝ) (K:ℝ) (signedKacCoefficients 1 ωG):ℝ)
  let d := (gaussianIntervalZeroCount (J:ℝ) (K:ℝ) (signedKacCoefficients (-1) ωG):ℝ)
  change |(a+b)-(c+d)| ≤ 2
  have hp' : |a-c| ≤ 1 := by
    simpa only [a,c,ωG,show signedKacCoefficients 1 (ξ ω)=ξ ω from hx₁,η] using h₁
  have hn' : |b-d| ≤ 1 := h₂
  rw [show a+b-(c+d)=(a-c)+(b-d) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hp',hn'])

end KacLimitSet2611
