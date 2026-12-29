import KacFiniteMomentLimitSet.GaussianSechHigherJets
import KacFiniteMomentLimitSet.SpectralJetExpansion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 Finset
open scoped BigOperators RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem gaussianSechHigherJets_variance_spectral {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    variance (∑ i, a i • gaussianSechHigherJetL2 (n i) (u i) : Lp ℝ 2 gaussianCoefficientMeasure) gaussianCoefficientMeasure =
      ∫ freq : ℝ, ‖spectralJetAmplitude a n u freq‖ ^ 2 * gaussianSpectralDensity freq := by
  classical
  let S : Lp ℝ 2 gaussianCoefficientMeasure := ∑ i, a i • gaussianSechHigherJetL2 (n i) (u i)
  have hMean : (∫ sample, S sample ∂gaussianCoefficientMeasure) = 0 := by
    rw [l2_integral_eq_inner_one]
    unfold S
    rw [inner_sum]
    apply sum_eq_zero
    intro i _
    rw [real_inner_smul_right, ← l2_integral_eq_inner_one, gaussianSechHigherJetL2_mean _ (hu i), mul_zero]
  change variance S gaussianCoefficientMeasure = _
  rw [l2_variance_eq, hMean, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  apply Complex.ofReal_inj.mp
  calc
    (⟪S, S⟫ : ℂ) = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) *
        (⟪gaussianSechHigherJetL2 (n i) (u i), gaussianSechHigherJetL2 (n j) (u j)⟫ : ℂ) := by
      dsimp only [S]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Complex.ofReal_sum, Complex.ofReal_mul]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [real_inner_comm (gaussianSechHigherJetL2 (n j) (u j)) (gaussianSechHigherJetL2 (n i) (u i))]
      ring
    _ = ∑ i, ∑ j, ((a i * a j : ℝ) : ℂ) * (-1 : ℂ) ^ n j *
        gaussianSpectralJet (n i + n j) (u i - u j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [gaussianSechHigherJetL2_inner_spectral _ _ (hu i) (hu j)]
      ring
    _ = _ := (spectralJetAmplitude_square_integral a n u).symm

theorem gaussianSechHigherJetValues_variance_spectral {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    variance (fun sample => ∑ i, a i * gaussianSechHigherJetL2 (n i) (u i) sample) gaussianCoefficientMeasure =
      ∫ freq : ℝ, ‖spectralJetAmplitude a n u freq‖ ^ 2 * gaussianSpectralDensity freq := by
  rw [← variance_congr (l2_weighted_finset_sum_ae univ a (fun i => gaussianSechHigherJetL2 (n i) (u i)))]
  exact gaussianSechHigherJets_variance_spectral a n u hu

end KacFiniteMomentLimitSet
