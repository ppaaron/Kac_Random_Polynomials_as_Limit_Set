import KacFiniteMomentLimitSet.UniformQuantileTransport
import KacLimitSet2611.ExactFiniteQuantileBlocks
import KacLimitSet2611.FiniteBlockErrorMoments

set_option autoImplicit false

/-! Exact full-vector Gaussian couplings with a quadratic rate uniform
over a class of laws with a common (2+gamma)-moment bound. -/

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem uniform_finite_block_quadratic_coupling
    {γ M : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => |x| ^ (2 + γ)) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) ≤ M →
      ∀ d > (0 : ℕ), ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
        IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        (∫ z, (normalizedFiniteBlockSum z.1 - normalizedFiniteBlockSum z.2) ^ 2 ∂P) ≤
          C * (d : ℝ) ^ (-γ / 256) := by
  obtain ⟨C, hC, hRate⟩ := uniform_standardized_quantile_fractional_rate hγ hγ₁ hM
  refine ⟨C, hC, ?_⟩
  intro ν _ hMoment hMean hSecond hBound d hd
  obtain ⟨P, hP, hFirst, hSecondLaw, hExact⟩ := exists_iid_gaussian_finiteBlock_quantile_coupling (ν := ν) hd
  refine ⟨P, hP, hFirst, hSecondLaw, ?_⟩
  rw [hExact]
  exact hRate ν hMoment hMean hSecond hBound d hd

theorem uniform_finite_block_total_error_coupling
    {γ M : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x : ℝ => |x| ^ (2 + γ)) ν →
      (∫ x : ℝ, x ∂ν) = 0 → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
      (∫ x : ℝ, |x| ^ (2 + γ) ∂ν) ≤ M →
      ∀ d > (0 : ℕ), ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
        IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        MemLp finiteBlockTotalError 2 P ∧ (∫ z, finiteBlockTotalError z ∂P) = 0 ∧
        (∫ z, (finiteBlockTotalError z) ^ 2 ∂P) ≤ C * (d : ℝ) ^ (1 - γ / 256) := by
  obtain ⟨C, hC, hCouple⟩ := uniform_finite_block_quadratic_coupling hγ hγ₁ hM
  refine ⟨C, hC, ?_⟩
  intro ν _ hMoment hMean hSecond hBound d hd
  obtain ⟨P, hP, hFirst, hSecondLaw, hQuadratic⟩ := hCouple ν hMoment hMean hSecond hBound d hd
  have hMom := finiteBlockTotalError_moments hd hMean hSecond hFirst hSecondLaw
  refine ⟨P, hP, hFirst, hSecondLaw, hMom.1, hMom.2.1, ?_⟩
  rw [hMom.2.2]
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  calc
    _ ≤ (d : ℝ) * (C * (d : ℝ) ^ (-γ / 256)) := mul_le_mul_of_nonneg_left hQuadratic hd₀.le
    _ = C * ((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-γ / 256)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hd₀]; congr 2; ring

end KacFiniteMomentLimitSet
