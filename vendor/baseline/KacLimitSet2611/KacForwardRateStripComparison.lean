import KacLimitSet2611.GaussianForwardUnitRate
import KacLimitSet2611.KacForwardSymmetricStrip

/-! Forward strip counts are stable whenever the Gaussian comparison
holds at a fixed positive exponential rate. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

def KacForwardUnitC1Approximation (q σ : ℝ) (ξ G : ℕ → ℝ) : Prop :=
  ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j ≥ J,
    ∀ t∈Icc (j:ℝ) ((j:ℝ)+1), t ≤ gaussianFiniteCoreEndpoint n+1 →
      let f := kacSechEval (signedKacCoefficients σ ξ) n
      let F := fun u => gaussianRegularProcess u (signedKacCoefficients σ G)
      |f t-F t| < gaussianForwardRateTolerance q j ∧
        |deriv f t-deriv F t| < gaussianForwardRateTolerance q j

theorem ae_kacForward_signed_integer_interval_count_comparison_at_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ G : Ω → ℕ → ℝ) (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    {q : ℝ} (hq : 0<q)
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0) {σ : ℝ} (hσ : |σ|=1)
    (hc : ∀ᵐ ω ∂μ, KacForwardUnitC1Approximation q σ (ξ ω) (G ω)) :
    ∀ᵐ ω ∂μ, ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J ≥ A, ∀ K ≥ J,
      (K:ℝ) ≤ gaussianFiniteCoreEndpoint n+1 →
      |(realRootCount (kacPolynomial (signedKacCoefficients σ (ξ ω)) n)
          (Icc (Real.tanh (J:ℝ)) (Real.tanh (K:ℝ))):ℝ)-
        (gaussianIntervalZeroCount (J:ℝ) (K:ℝ) (signedKacCoefficients σ (G ω)):ℝ)| ≤ 1 := by
  have hGs := (signedKacCoefficients_measurePreserving hσ).comp hG
  have hgood := hGs.quasiMeasurePreserving.ae (ae_gaussian_forward_unit_cells_good_at_rate hq)
  filter_upwards [hc,
    hgood,hξ] with ω ⟨J₁,hclo⟩ hgoodω ⟨j₀,hj₀⟩
  obtain ⟨J₂,hgood'⟩ := eventually_atTop.mp hgoodω
  refine ⟨max J₁ J₂,?_⟩
  filter_upwards [hclo,eventually_ge_atTop j₀] with n hclon hn J hJ K hK hKn
  let X := signedKacCoefficients σ (ξ ω)
  let Y := signedKacCoefficients σ (G ω)
  have hP : kacPolynomial X n≠0 := kacPolynomial_signed_ne_zero hn hj₀ (by
    intro h
    rw [h,abs_zero] at hσ
    norm_num at hσ)
  let f := fun t => gaussianRegularProcess t Y
  let p := kacSechEval X n
  have hclose (i : ℕ) (hJi : J ≤ i) (hiK : i < K) (t : ℝ)
      (ht : t∈Icc (i:ℝ) ((i:ℝ)+1)) :
      |f t-p t| < (gaussianForwardRateTolerance q) i ∧
        |deriv f t-deriv p t| < (gaussianForwardRateTolerance q) i := by
    have hi : (i:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hiK)
    have h := hclon i ((le_max_left _ _).trans (hJ.trans hJi)) t ht (ht.2.trans (hi.trans hKn))
    simpa only [f,p,X,Y,abs_sub_comm] using h
  have h := abs_ncard_zeroSet_integer_interval_le_one (gaussianRegularProcess_continuous Y)
    (differentiable_kacSechEval X n).continuous hK (gaussianForwardRateTolerance q) (fun _ => Real.exp_pos _)
    (gaussianIntervalZeroCount_finite _ _ _) (kacSechEval_interval_zeroSet_finite hP _ _)
    (fun i hi _ => hgood' i ((le_max_right _ _).trans (hJ.trans hi))) hclose
  rw [ncard_kacSechEval_interval_eq_realRootCount hP,abs_sub_comm] at h
  exact h

theorem ae_kacForward_symmetric_integer_strip_count_comparison_at_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ G : Ω → ℕ → ℝ) (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    {q : ℝ} (hq : 0<q)
    (hc : ∀ σ : ℝ, |σ|=1 → ∀ᵐ ω ∂μ, KacForwardUnitC1Approximation q σ (ξ ω) (G ω))
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0) :
    ∀ᵐ ω ∂μ, ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J ≥ A, 0 < J → ∀ K ≥ J,
      (K:ℝ) ≤ gaussianFiniteCoreEndpoint n+1 →
      |(realRootCount (kacPolynomial (ξ ω) n) (kacReciprocalMainWindow (J:ℝ) (K:ℝ)):ℝ)-
        (gaussianSymmetricStripCount (J:ℝ) (K:ℝ) (G ω):ℝ)| ≤ 2 := by
  have hplus : |(1:ℝ)|=1 := by norm_num
  have hminus : |(-1:ℝ)|=1 := by norm_num
  have hp := ae_kacForward_signed_integer_interval_count_comparison_at_rate ξ G hG hq hξ hplus (hc 1 hplus)
  have hn := ae_kacForward_signed_integer_interval_count_comparison_at_rate ξ G hG hq hξ hminus (hc (-1) hminus)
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
