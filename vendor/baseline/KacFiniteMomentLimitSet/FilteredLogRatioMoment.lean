import KacFiniteMomentLimitSet.FiniteLogRatioMoment
import KacFiniteMomentLimitSet.AnalyticEnvelopeProduct
import KacFiniteMomentLimitSet.NegativeQuarterMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_grid_log_ratio_moment (k : ℕ) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 0 < m → ∀ P : Fin m → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) → ∀ u₀ : ℝ, 2 ≤ u₀ →
      ∀ f : Fin m → (ℕ → ℝ) → ℝ, (∀ i sample, 0 ≤ f i sample) → ∀ M : ℝ,
      (∀ i, ∀ n : ℕ, Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) →
      Integrable (fun sample => Real.exp ((∑ i : Fin m, Real.log
        (2 * (1 + f i sample) / |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample|)) / 8)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp ((∑ i : Fin m, Real.log
        (2 * (1 + f i sample) / |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample|)) / 8)
        ∂gaussianCoefficientMeasure) ≤
        (2 : ℝ) ^ m * ((1 + M) * (8 : ℝ) ^ m * (m.factorial : ℝ) + (K * (m : ℝ)) ^ m) := by
  obtain ⟨K, hK, hNegative⟩ := filteredGaussian_grid_negative_quarter_moment k hb hb₁
  refine ⟨K, hK, ?_⟩
  intro m hm P hP hDegree u₀ hu₀ f hf M hMom
  have hTime (i : Fin m) : 2 ≤ u₀ + b * (i.val : ℝ) :=
    hu₀.trans (le_add_of_nonneg_right (mul_nonneg hb.le (Nat.cast_nonneg _)))
  have hfMeas (i : Fin m) : AEStronglyMeasurable (f i) gaussianCoefficientMeasure := by
    simpa only [pow_one] using (hMom i 1).1.aestronglyMeasurable
  have hgMeas (i : Fin m) : AEStronglyMeasurable
      (filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ))) gaussianCoefficientMeasure :=
    (filteredGaussianProcessL2_measurable (P i) _).aestronglyMeasurable.congr
      (filteredGaussianProcess_ae_eq_L2 (P i) _).symm
  have hA := nonnegative_factorial_family_product_moment hm f hf M hMom
  have hB := hNegative m hm P hP hDegree u₀ hu₀
  have h := finite_log_ratio_exponential_moment m f
    (fun i => filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ))) hfMeas hgMeas hf
    (fun i => filteredGaussianProcess_ne_zero_ae (hP i) (hTime i)) hA.1 hB.1
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (add_le_add hA.2 hB.2) (by positivity))⟩

end KacFiniteMomentLimitSet
