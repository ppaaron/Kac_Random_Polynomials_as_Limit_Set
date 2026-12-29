import KacSecondMomentLimitSet.ForwardGaussianTail
import KacSecondMomentLimitSet.GaussianFutureEnvelope

set_option autoImplicit false

open MeasureTheory Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem gaussian_forward_core_fixed_precision {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
        gaussianCoefficientMeasure.real E ≤ K * Real.exp (-(D * T)) ∧
        ∀ g ∉ E, ∀ σ : ℝ, |σ| = 1 → ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
          z.re ≤ gaussianCoreRight T →
          ‖gaussianComplexSechSeries (signedKacCoefficients σ g) z -
            (Complex.cosh z)⁻¹ * (kacPolynomial g n).eval₂ Complex.ofRealHom ((σ : ℂ) * Complex.tanh z)‖ ≤ ε := by
  obtain ⟨C, K, hC, hK, hEnvelope⟩ := gaussian_future_envelope_tail hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [forward_gaussian_core_tail_uniform_tolerance (by norm_num : (0 : ℝ) < 1)
    hC.le (-Real.log ε), eventually_ge_atTop (1 : ℝ)] with T hTail hT
  intro n hn
  let E : Set (ℕ → ℝ) := {g | ∃ k : ℕ, C * T * ((k : ℝ) + 1) < |g (k + (n + 1))|}
  refine ⟨E, (hEnvelope n T hT).1, (hEnvelope n T hT).2, ?_⟩
  intro g hg σ hσ z hx hy hz
  have hCoefficients (k : ℕ) : |g (k + (n + 1))| ≤ C * T * ((k : ℝ) + 1) :=
    le_of_not_gt (fun h => hg ⟨k, h⟩)
  have hh := hTail n hn g hCoefficients σ hσ z hx hy hz
  simpa only [Real.rpow_zero, mul_one, neg_neg, Real.exp_log hε] using hh

end KacSecondMomentLimitSet
