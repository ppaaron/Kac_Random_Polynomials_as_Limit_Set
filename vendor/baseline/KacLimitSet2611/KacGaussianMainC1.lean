import KacLimitSet2611.KacCoreC1Tail
import KacLimitSet2611.KacMainWindowComparison
import KacLimitSet2611.GaussianFiniteCoreEvents
import KacLimitSet2611.GaussianDegreeProcess
import KacLimitSet2611.GaussianForwardCoordinates

/-! The finite reciprocal polynomial is close in value and first
derivative to the full bilateral Gaussian comparison process. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

private theorem kacSechPowerSeries_signed {σ : ℝ} (hσ : |σ|=1) (ξ : ℕ → ℝ) :
    kacSechPowerSeries (signedKacCoefficients σ ξ) = fun t => kacSechPowerSeries ξ (σ*t) := by
  have h : σ=1 ∨ σ=(-1:ℝ) := (abs_eq (show (0:ℝ)≤1 by norm_num)).mp hσ
  rcases h with rfl | rfl
  · funext t
    simp only [one_mul,kacSechPowerSeries,gaussianPowerSeries,signedKacCoefficients,one_pow]
  · funext t
    simp only [kacSechPowerSeries,neg_one_mul,Real.cosh_neg,Real.tanh_neg,gaussianPowerSeries]
    congr 1
    apply tsum_congr
    intro j
    rw [signedKacCoefficients,neg_pow]
    ring

private theorem kacSechEval_signed_reverse_eq_backward (σ : ℝ) (ω : ℤ → ℝ) (n : ℕ) :
    kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n (gaussianForwardCoefficients ω))) n =
      kacSechEval (signedKacCoefficients σ (gaussianBackwardCoefficients (n:ℤ) ω)) n := by
  funext t
  simp only [kacSechEval,kacEval]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [signedKacCoefficients,reverseKacCoefficients,gaussianForwardCoefficients,
    gaussianBackwardCoefficients,Nat.cast_sub h]

theorem ae_gaussianDegreeProcess_signed_C1_truncation_le (M : ℕ) (c : ℝ) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ᶠ n : ℕ in atTop,
      ∀ σ : ℝ, |σ|=1 → ∀ t : ℝ, |t|≤gaussianFiniteCoreEndpoint n+c →
        let f := fun u => gaussianDegreeProcess (n:ℤ) (σ*u) ω
        let g := kacSechEval (signedKacCoefficients σ
          (reverseKacCoefficients n (gaussianForwardCoefficients ω))) n
        let d := (((n:ℝ)+1)^M)⁻¹
        |f t-g t|≤d ∧ |deriv f t-deriv g t|≤d := by
  let E (n : ℕ) := gaussianBackwardCoefficients (n:ℤ) ⁻¹' gaussianFiniteCoefficientEnvelopeBad n
  have hs : Summable (fun n => gaussianBilateralMeasure.real (E n)) := by
    have h (n : ℕ) : MeasurePreserving (gaussianBackwardCoefficients (n:ℤ))
        gaussianBilateralMeasure gaussianCoefficientMeasure :=
      ⟨measurable_gaussianBackwardCoefficients _,gaussianBackwardCoefficients_map _⟩
    have hh (n : ℕ) : gaussianBilateralMeasure.real (E n) =
        gaussianCoefficientMeasure.real (gaussianFiniteCoefficientEnvelopeBad n) :=
      (h n).measureReal_preimage (measurableSet_gaussianFiniteCoefficientEnvelopeBad n).nullMeasurableSet
    simpa only [hh] using summable_gaussianFiniteCoefficientEnvelopeBad
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs,gaussianDegreeProcess_eq_series_ae]
    with ω hω hseries
  filter_upwards [hω,eventually_kacSechCore_value_deriv_truncation_le M c] with n hn htr σ hσ t ht
  dsimp only
  let Y := gaussianBackwardCoefficients (n:ℤ) ω
  have hs : (fun u => gaussianDegreeProcess (n:ℤ) (σ*u) ω)=kacSechPowerSeries (signedKacCoefficients σ Y) := by
    rw [kacSechPowerSeries_signed hσ]
    funext u
    exact hseries _ _
  have hY (j : ℕ) : |signedKacCoefficients σ Y j| ≤ ((n:ℝ)+1)*((j:ℝ)+1) := by
    rw [signedKacCoefficients, abs_mul,abs_pow,hσ,one_pow,one_mul]
    exact not_lt.mp (fun hj => hn ⟨j,hj⟩)
  rw [congrFun hs t,hs,kacSechEval_signed_reverse_eq_backward]
  exact htr _ hY t ht

private theorem eventually_inv_degree_le_exp_neg_mainStart {κ : ℝ} (hκ : κ<1) :
    ∀ᶠ n : ℕ in atTop, (((n:ℝ)+1)^1)⁻¹≤Real.exp (-kacMainWindowStart κ n) := by
  filter_upwards [(tendsto_kacMainWindowStart_div_log hκ).eventually
      (eventually_le_nhds (show (0:ℝ)<1 by norm_num)),
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (1:ℕ)] with n hn hl hn₁
  have he : kacMainWindowStart κ n≤Real.log (n:ℝ) := by
    have h := (div_le_iff₀ hl).mp hn
    rwa [one_mul] at h
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have h := he.trans (Real.log_le_log hn' (by linarith : (n:ℝ) ≤ (n:ℝ)+1))
  rw [pow_one,←Real.exp_log (show 0<(n:ℝ)+1 by positivity),←Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg h)

theorem ae_kacReciprocal_C1_close_to_bilateralGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℕ → ℝ) (g : Ω → ℤ → ℝ) (hg : MeasurePreserving g μ gaussianBilateralMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (gaussianForwardCoefficients (g ω)))
    {β κ : ℝ} (hβ : 0<β) (hβ₁ : β≤1) (hκ : κ<β) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ σ : ℝ, |σ|=1 → ∀ t ∈ Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n),
        let f := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n (ξ ω))) n
        let G := fun u => gaussianDegreeProcess (n:ℤ) (σ*u) (g ω)
        let δ := 2*Real.exp (-kacMainWindowStart κ n)
        |f t-G t|<δ ∧ |deriv f t-deriv G t|<δ := by
  have hG := hg.quasiMeasurePreserving.ae (ae_gaussianDegreeProcess_signed_C1_truncation_le 1 0)
  filter_upwards [hc,hG] with ω hξ hw
  filter_upwards [hξ.eventually_reverseSechEval_close hβ hκ,hw,
    eventually_inv_degree_le_exp_neg_mainStart (hκ.trans_le hβ₁)] with n hn htr hinv σ hσ t ht
  have ht' : |t|≤gaussianFiniteCoreEndpoint n+0 := by
    have hp : 0≤kacMainWindowStart β n := Real.rpow_nonneg (Real.log_natCast_nonneg n) _
    rw [abs_of_nonneg (hp.trans ht.1),add_zero]
    exact ht.2
  obtain ⟨hv,hd⟩ := hn σ hσ t ht.1
  obtain ⟨hV,hD⟩ := htr σ hσ t ht'
  dsimp only at hv hd hV hD ⊢
  have hV' := hV.trans hinv
  have hD' := hD.trans hinv
  rw [abs_sub_comm] at hV' hD'
  constructor
  · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le hv hV').trans_eq (by ring))
  · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le hd hD').trans_eq (by ring))

end KacLimitSet2611

