import KacFiniteMomentLimitSet.FilteredSubgridNegativeMoment
import KacFiniteMomentLimitSet.FiniteLogRatioMoment
import KacFiniteMomentLimitSet.AnalyticEnvelopeProduct
import KacFiniteMomentLimitSet.CountLogMomentBudget

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_subgrid_log_ratio_moment (k : ℕ) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ N m : ℕ, 0 < m → ∀ e : Fin m → Fin N, Function.Injective e →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u₀ : ℝ, 2 ≤ u₀ →
      ∀ f : Fin m → (ℕ → ℝ) → ℝ, (∀ i sample, 0 ≤ f i sample) → ∀ M : ℝ,
      (∀ i, ∀ n : ℕ, Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) →
      Integrable (fun sample => Real.exp ((∑ i : Fin m, Real.log
        (2 * (1 + f i sample) / |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample|)) / 8)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp ((∑ i : Fin m, Real.log
        (2 * (1 + f i sample) / |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample|)) / 8)
        ∂gaussianCoefficientMeasure) ≤
        (2 : ℝ) ^ m * ((1 + M) * (8 : ℝ) ^ m * (m.factorial : ℝ) + (K * (m : ℝ)) ^ m) := by
  obtain ⟨K, hK, hNegative⟩ := filteredGaussian_subgrid_negative_quarter_moment k hb hb₁
  refine ⟨K, hK, ?_⟩
  intro N m hm e he P hP hDegree u₀ hu₀ f hf M hMom
  have hTime (i : Fin m) : 2 ≤ u₀ + b * ((e i).val : ℝ) :=
    hu₀.trans (le_add_of_nonneg_right (mul_nonneg hb.le (Nat.cast_nonneg _)))
  have hfMeas (i : Fin m) : AEStronglyMeasurable (f i) gaussianCoefficientMeasure := by
    simpa only [pow_one] using (hMom i 1).1.aestronglyMeasurable
  have hgMeas (i : Fin m) : AEStronglyMeasurable
      (filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ))) gaussianCoefficientMeasure :=
    (filteredGaussianProcessL2_measurable P _).aestronglyMeasurable.congr
      (filteredGaussianProcess_ae_eq_L2 P _).symm
  have hA := nonnegative_factorial_family_product_moment hm f hf M hMom
  have hB := hNegative N m hm e he P hP hDegree u₀ hu₀
  have h := finite_log_ratio_exponential_moment m f
    (fun i => filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ))) hfMeas hgMeas hf
    (fun i => filteredGaussianProcess_ne_zero_ae hP (hTime i)) hA.1 hB.1
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (add_le_add hA.2 hB.2) (by positivity))⟩

theorem filteredGaussian_subgrid_log_ratio_tail (k : ℕ) {κ C M b : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hC : 0 < C) (hM : 0 ≤ M) (hb : 0 < b) (hb₁ : b ≤ 1) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N m : ℕ, 0 < m → (m : ℝ) ≤ C * (1 + T ^ κ) →
      ∀ e : Fin m → Fin N, Function.Injective e → ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k →
      ∀ u₀ : ℝ, 2 ≤ u₀ → ∀ f : Fin m → (ℕ → ℝ) → ℝ, (∀ i sample, 0 ≤ f i sample) →
      (∀ i, ∀ n : ℕ, Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) →
      gaussianCoefficientMeasure.real {sample | 8 * (D + 1) * T ≤
        ∑ i : Fin m, Real.log (2 * (1 + f i sample) /
          |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample|)} ≤ Real.exp (-D * T) := by
  obtain ⟨K, hK, hLog⟩ := filteredGaussian_subgrid_log_ratio_moment k hb hb₁
  filter_upwards [eventually_count_log_moment_budget hκ hκ₁ hC hK hM (by norm_num : (0 : ℝ) < 1)] with T hBudget
  intro N m hm hmBound e he P hP hDegree u₀ hu₀ f hf hMoment
  have h := hLog N m hm e he P hP hDegree u₀ hu₀ f hf M hMoment
  let L (sample : ℕ → ℝ) : ℝ := ∑ i : Fin m, Real.log (2 * (1 + f i sample) /
    |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample|)
  have hFunction : (fun sample => Real.exp ((1 / 8 : ℝ) * L sample)) =
      (fun sample => Real.exp ((∑ i : Fin m, Real.log (2 * (1 + f i sample) /
        |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample|)) / 8)) := by
    funext sample
    congr 1
    dsimp only [L]
    ring
  have hMGFInt : Integrable (fun sample => Real.exp ((1 / 8 : ℝ) * L sample)) gaussianCoefficientMeasure := by
    rw [hFunction]
    exact h.1
  have hMGF : mgf L gaussianCoefficientMeasure (1 / 8 : ℝ) ≤ Real.exp T := by
    unfold mgf
    rw [hFunction]
    exact h.2.trans (by simpa only [one_mul] using hBudget m hmBound)
  have hTail := measure_ge_le_exp_mul_mgf (X := L) (8 * (D + 1) * T)
    (by norm_num : (0 : ℝ) ≤ 1 / 8) hMGFInt
  change gaussianCoefficientMeasure.real {sample | 8 * (D + 1) * T ≤ L sample} ≤ _
  calc
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (8 * (D + 1) * T)) * mgf L gaussianCoefficientMeasure (1 / 8 : ℝ) := hTail
    _ ≤ Real.exp (-(1 / 8 : ℝ) * (8 * (D + 1) * T)) * Real.exp T :=
      mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
