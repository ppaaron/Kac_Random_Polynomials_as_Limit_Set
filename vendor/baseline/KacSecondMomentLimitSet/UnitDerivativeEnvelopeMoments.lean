import KacSecondMomentLimitSet.UnitDerivativeEnvelope
import KacSecondMomentLimitSet.FourExponentialAverage

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_unit_derivative_envelope_frame_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (u : Fin m → ℝ) (L : ℝ),
      0 < L → (∀ i, 0 < u i) →
      (∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) →
      Integrable (fun sample => Real.exp (∑ i, gaussianUnitDerivativeEnvelope (u i) sample)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp (∑ i, gaussianUnitDerivativeEnvelope (u i) sample) ∂gaussianCoefficientMeasure) ≤
        2 * Real.exp ((Real.log 2 + C * (1 + 2 / L) / 2) * m) := by
  obtain ⟨Cp, hCp, hPoint⟩ := gaussian_higher_path_frame_exponential_bound 3
  obtain ⟨Ci, hCi, hIntegral⟩ := gaussian_unit_jet_integral_frame_exponential_bound 3
  let C := Cp + Ci
  have hC : 0 < C := add_pos hCp hCi
  refine ⟨C, hC, ?_⟩
  intro m u L hL hu hSep
  let R : ℝ := 2 * (2 : ℝ) ^ m * Real.exp (C * (1 + 2 / L) * m / 2)
  have hIncrease {B : ℝ} (hB : B ≤ C) :
      2 * (2 : ℝ) ^ m * Real.exp (B * (1 + 2 / L) * m / 2) ≤ R := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hh := mul_le_mul_of_nonneg_right hB
      (show 0 ≤ (1 + 2 / L) * (m : ℝ) / 2 by positivity)
    nlinarith only [hh]
  let f₁ (sample : ℕ → ℝ) := ∑ i, |iteratedDeriv 1 (fun t => gaussianRegularProcess t sample) (u i)|
  let f₂ (sample : ℕ → ℝ) := ∑ i, |iteratedDeriv 2 (fun t => gaussianRegularProcess t sample) (u i)|
  let f₃ (sample : ℕ → ℝ) := ∑ i, gaussianUnitJetIntegral 2 (u i) sample
  let f₄ (sample : ℕ → ℝ) := ∑ i, gaussianUnitJetIntegral 3 (u i) sample
  have h1 := hPoint m (fun _ => 1) (fun _ => by norm_num) u L hL hu hSep
  have h2 := hPoint m (fun _ => 2) (fun _ => by norm_num) u L hL hu hSep
  have h3 := hIntegral m (fun _ => 2) (fun _ => by norm_num) u L hL hu hSep
  have h4 := hIntegral m (fun _ => 3) (fun _ => le_rfl) u L hL hu hSep
  have hpC : Cp ≤ C := le_add_of_nonneg_right hCi.le
  have hiC : Ci ≤ C := le_add_of_nonneg_left hCp.le
  have hMeas : AEStronglyMeasurable (fun sample => (f₁ sample + f₂ sample + f₃ sample + f₄ sample) / 4)
      gaussianCoefficientMeasure := by
    have hm1 : Measurable f₁ := Finset.measurable_sum _ (fun i _ => (measurable_gaussianRegularHigherJet 1 (u i)).abs)
    have hm2 : Measurable f₂ := Finset.measurable_sum _ (fun i _ => (measurable_gaussianRegularHigherJet 2 (u i)).abs)
    have hm3 : Measurable f₃ := Finset.measurable_sum _ (fun i _ => measurable_gaussianUnitJetIntegral 2 (u i))
    have hm4 : Measurable f₄ := Finset.measurable_sum _ (fun i _ => measurable_gaussianUnitJetIntegral 3 (u i))
    exact (((hm1.add hm2).add hm3).add hm4).div_const 4 |>.aestronglyMeasurable
  have hh := random_fourth_average_exponential_bound f₁ f₂ f₃ f₄ R hMeas
    ⟨h1.1, h1.2.trans (hIncrease hpC)⟩ ⟨h2.1, h2.2.trans (hIncrease hpC)⟩
    ⟨h3.1, h3.2.trans (hIncrease hiC)⟩ ⟨h4.1, h4.2.trans (hIncrease hiC)⟩
  have hEq (sample : ℕ → ℝ) : (f₁ sample + f₂ sample + f₃ sample + f₄ sample) / 4 =
      ∑ i, gaussianUnitDerivativeEnvelope (u i) sample := by
    dsimp only [gaussianUnitDerivativeEnvelope, f₁, f₂, f₃, f₄]
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib]
  simp only [hEq] at hh
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  have hPower : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  dsimp only [R]
  rw [hPower, mul_assoc, ← Real.exp_add]
  congr 2
  ring

end KacSecondMomentLimitSet
