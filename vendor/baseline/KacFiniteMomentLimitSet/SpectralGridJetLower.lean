import KacFiniteMomentLimitSet.SpectralGridJetAlias
import KacFiniteMomentLimitSet.SpectralBandBudget
import KacFiniteMomentLimitSet.GaussianSechSpectralGram

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem spectralGridJetCoefficient_energy (N k : ℕ) (a : Fin N → Fin (k + 1) → ℝ) {b : ℝ}
    (hb : 0 < b) (q : Fin (k + 1)) :
    (∫ freq : ℝ in -Real.pi / b..Real.pi / b, ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) =
      (2 * Real.pi / b) * ∑ i : Fin N, a i q ^ 2 := by
  unfold spectralGridJetCoefficient
  rw [spectral_grid_amplitude_energy N _ hb]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem spectralGridJetAmplitude_continuous (N k : ℕ) (a : Fin N → Fin (k + 1) → ℝ) (u₀ b : ℝ) :
    Continuous (spectralGridJetAmplitude N k a u₀ b) := by
  unfold spectralGridJetAmplitude spectralJetAmplitude spectralJetFeature
  exact continuous_finset_sum _ (fun p _ => by fun_prop)

theorem spectral_grid_jet_integral_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ a : Fin N → Fin (k + 1) → ℝ, ∀ u₀ b : ℝ,
      0 < b → b ≤ 1 →
      ((c * Real.pi / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) *
        (∑ i : Fin N, ∑ q : Fin (k + 1), a i q ^ 2) ≤
      ∫ freq : ℝ, ‖spectralGridJetAmplitude N k a u₀ b freq‖ ^ 2 * gaussianSpectralDensity freq := by
  obtain ⟨c, hc, hPoint⟩ := spectral_grid_jet_alias_point_lower k
  refine ⟨c, hc, ?_⟩
  intro N a u₀ b hb hb₁
  let K : ℝ := (c / 2) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))
  let F : ℝ → ℝ := fun freq => ‖spectralGridJetAmplitude N k a u₀ b freq‖ ^ 2 * gaussianSpectralDensity freq
  have hF : Integrable F := spectralJetAmplitude_square_integrable _ _ _
  have hFNonneg : ∀ freq, 0 ≤ F freq := fun freq => mul_nonneg (sq_nonneg _) (gaussianSpectralDensity_positive freq).le
  have hFContinuous : Continuous F :=
    ((spectralGridJetAmplitude_continuous N k a u₀ b).norm.pow 2).mul gaussianSpectralDensity_continuous
  have hCoefficient (q : Fin (k + 1)) : Continuous (fun freq : ℝ => ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) :=
    (spectralGridAmplitude_continuous N (fun i => (a i q : ℂ)) b).norm.pow 2
  have hLeft : Continuous (fun freq : ℝ => K * ∑ q : Fin (k + 1), ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) :=
    continuous_const.mul (continuous_finset_sum _ (fun q _ => hCoefficient q))
  have hShift (l : Fin (k + 1)) : Continuous (fun freq : ℝ => F (freq + 2 * Real.pi * (l.val : ℝ) / b)) :=
    hFContinuous.comp (continuous_id.add continuous_const)
  have hRight : Continuous (fun freq : ℝ => ∑ l : Fin (k + 1), F (freq + 2 * Real.pi * (l.val : ℝ) / b)) :=
    continuous_finset_sum _ (fun l _ => hShift l)
  have hBand : -Real.pi / b ≤ Real.pi / b := by
    have h : 0 < Real.pi / b := div_pos Real.pi_pos hb
    rw [neg_div]
    linarith only [h]
  have hIntegral := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hBand (hLeft.intervalIntegrable _ _)
    (hRight.intervalIntegrable _ _) (fun freq hfreq => hPoint N a u₀ b hb hb₁ freq hfreq)
  have hLeftValue :
      (∫ freq : ℝ in -Real.pi / b..Real.pi / b, K * ∑ q : Fin (k + 1), ‖spectralGridJetCoefficient N k a b freq q‖ ^ 2) =
        K * (2 * Real.pi / b) * (∑ i : Fin N, ∑ q : Fin (k + 1), a i q ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum (fun q _ => (hCoefficient q).intervalIntegrable _ _)]
    simp_rw [spectralGridJetCoefficient_energy N k a hb]
    rw [← mul_sum]
    rw [sum_comm]
    ring
  rw [hLeftValue, intervalIntegral.integral_finset_sum (fun l _ => (hShift l).intervalIntegrable _ _)] at hIntegral
  have hBudget := spectral_alias_integral_budget hF hFNonneg (k + 1) hb
  have h := hIntegral.trans hBudget
  convert h using 1
  dsimp only [K]
  ring

theorem gaussianSech_grid_higher_jet_variance_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ a : Fin N → Fin (k + 1) → ℝ, ∀ u₀ b : ℝ,
      0 < u₀ → 0 < b → b ≤ 1 →
      ((c * Real.pi / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) *
        (∑ i : Fin N, ∑ q : Fin (k + 1), a i q ^ 2) ≤
      variance (∑ p : Fin N × Fin (k + 1), a p.1 p.2 •
        gaussianSechHigherJetL2 p.2.val (u₀ + b * (p.1.val : ℝ)) : Lp ℝ 2 gaussianCoefficientMeasure) gaussianCoefficientMeasure := by
  obtain ⟨c, hc, hLower⟩ := spectral_grid_jet_integral_lower k
  refine ⟨c, hc, ?_⟩
  intro N a u₀ b hu₀ hb hb₁
  have hTimes (p : Fin N × Fin (k + 1)) : 0 < u₀ + b * (p.1.val : ℝ) :=
    add_pos_of_pos_of_nonneg hu₀ (mul_nonneg hb.le (Nat.cast_nonneg _))
  rw [gaussianSechHigherJets_variance_spectral _ _ _ hTimes]
  exact hLower N a u₀ b hb hb₁

end KacFiniteMomentLimitSet
