import KacFiniteMomentLimitSet.FiniteGramSchur
import KacFiniteMomentLimitSet.SamplingKernelBudget
import KacFiniteMomentLimitSet.FilteredCovarianceDecay

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_grid_variance_upper (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ v : Fin N → ℝ, ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b →
      variance (∑ i : Fin N, v i • filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) :
        Lp ℝ 2 gaussianCoefficientMeasure) gaussianCoefficientMeasure ≤
      (C * (1 + b⁻¹)) * (∑ i : Fin N, v i ^ 2) := by
  obtain ⟨C, hC, hDecay⟩ := filteredGaussianProcessL2_covariance_uniform_decay k
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro N P hP hDegree v u₀ b hu₀ hb
  let t : Fin N → ℝ := fun i => u₀ + b * (i.val : ℝ)
  let Y : Fin N → Lp ℝ 2 gaussianCoefficientMeasure := fun i => filteredGaussianProcessL2 (P i) (t i)
  have ht (i : Fin N) : 2 ≤ t i :=
    hu₀.trans (le_add_of_nonneg_right (mul_nonneg hb.le (Nat.cast_nonneg _)))
  have hInner (i j : Fin N) :
      |⟪Y i, Y j⟫| ≤ C * Real.exp (-b * |(i.val : ℝ) - (j.val : ℝ)|) := by
    have h := hDecay (P i) (P j) (hP i) (hP j) (hDegree i) (hDegree j) (t i) (t j) (ht i) (ht j)
    rw [l2_covariance_eq, filteredGaussianProcessL2_mean, filteredGaussianProcessL2_mean,
      zero_mul, sub_zero] at h
    have hDiff : t i - t j = b * ((i.val : ℝ) - (j.val : ℝ)) := by dsimp only [t]; ring
    rw [hDiff, abs_mul, abs_of_pos hb] at h
    simpa only [neg_mul] using h
  have hRow (i : Fin N) : (∑ j, |⟪Y i, Y j⟫|) ≤ (2 * C) * (1 + b⁻¹) := by
    calc
      _ ≤ ∑ j : Fin N, C * Real.exp (-b * |(i.val : ℝ) - (j.val : ℝ)|) := sum_le_sum (fun j _ => hInner i j)
      _ = C * ∑ j : Fin N, Real.exp (-b * |(i.val : ℝ) - (j.val : ℝ)|) := (mul_sum _ _ _).symm
      _ ≤ C * (1 + 2 / b) := mul_le_mul_of_nonneg_left (exponential_sampling_row_budget i hb) hC.le
      _ ≤ (2 * C) * (1 + b⁻¹) := by rw [div_eq_mul_inv]; nlinarith only [hC]
  have hNorm := finite_gram_row_schur_bound Y _ hRow v
  have hVariance : variance (∑ i, v i • Y i : Lp ℝ 2 gaussianCoefficientMeasure) gaussianCoefficientMeasure ≤
      ‖∑ i, v i • Y i‖ ^ 2 := by
    rw [l2_variance_eq, real_inner_self_eq_norm_sq]
    exact sub_le_self _ (sq_nonneg _)
  exact hVariance.trans hNorm

end KacFiniteMomentLimitSet
