import KacLimitSet2611.KacForwardC1Comparison
import KacLimitSet2611.GaussianForwardSignedLaw
import KacLimitSet2611.IntegerIntervalZeroComparison
import KacLimitSet2611.KacSechIntervalCount

/-! Forward counts on strips with integer endpoints track a fixed stationary
Gaussian path with a uniformly bounded error. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem kacPolynomial_signed_ne_zero {ξ : ℕ → ℝ} {n j : ℕ} (hj : j≤n)
    (hξ : ξ j≠0) {σ : ℝ} (hσ : σ≠0) :
    kacPolynomial (signedKacCoefficients σ ξ) n≠0 :=
  kacPolynomial_ne_zero ⟨j,hj,mul_ne_zero (pow_ne_zero j hσ) hξ⟩

theorem ae_kacForward_signed_integer_interval_count_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ G : Ω → ℕ → ℝ) (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (G ω))
    (hξ : ∀ᵐ ω ∂μ, ∃ j, ξ ω j≠0) {σ : ℝ} (hσ : |σ|=1) :
    ∀ᵐ ω ∂μ, ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J ≥ A, ∀ K ≥ J,
      (K:ℝ) ≤ gaussianFiniteCoreEndpoint n+1 →
      |(realRootCount (kacPolynomial (signedKacCoefficients σ (ξ ω)) n)
          (Icc (Real.tanh (J:ℝ)) (Real.tanh (K:ℝ))):ℝ)-
        (gaussianIntervalZeroCount (J:ℝ) (K:ℝ) (signedKacCoefficients σ (G ω)):ℝ)| ≤ 1 := by
  have hGs := (signedKacCoefficients_measurePreserving hσ).comp hG
  have hgood := hGs.quasiMeasurePreserving.ae ae_gaussian_forward_unit_cells_good
  filter_upwards [ae_kacForward_signed_C1_close_to_gaussian_of_logarithmic_coupling ξ G hG hc hσ,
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
      |f t-p t| < gaussianForwardTolerance i ∧
        |deriv f t-deriv p t| < gaussianForwardTolerance i := by
    have hi : (i:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hiK)
    have h := hclon i ((le_max_left _ _).trans (hJ.trans hJi)) t ht (ht.2.trans (hi.trans hKn))
    simpa only [f,p,X,Y,abs_sub_comm] using h
  have h := abs_ncard_zeroSet_integer_interval_le_one (gaussianRegularProcess_continuous Y)
    (differentiable_kacSechEval X n).continuous hK gaussianForwardTolerance (fun _ => Real.exp_pos _)
    (gaussianIntervalZeroCount_finite _ _ _) (kacSechEval_interval_zeroSet_finite hP _ _)
    (fun i hi _ => hgood' i ((le_max_right _ _).trans (hJ.trans hi))) hclose
  rw [ncard_kacSechEval_interval_eq_realRootCount hP,abs_sub_comm] at h
  exact h

end KacLimitSet2611
