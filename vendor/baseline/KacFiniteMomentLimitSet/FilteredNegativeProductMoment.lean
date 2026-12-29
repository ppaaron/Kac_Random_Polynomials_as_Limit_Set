import KacFiniteMomentLimitSet.FilteredSamplingDensity
import KacFiniteMomentLimitSet.GaussianNegativeProductMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Matrix Finset
open scoped RealInnerProductSpace

namespace KacFiniteMomentLimitSet

theorem filteredGaussianProcess_ne_zero_ae {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, filteredGaussianProcess P u sample ≠ 0 := by
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have hStandard : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by rw [ae_iff]; simp
  have h := ((filteredGaussianProcessL2_standardLaw hP hu).ae_iff (by fun_prop)).mpr hStandard
  filter_upwards [h, filteredGaussianProcess_ae_eq_L2 P u] with sample hsample hEq
  exact hEq ▸ hsample

theorem filteredGaussianSamplingCovariance_trace (N : ℕ) (P : Fin N → ℝ[X])
    (hP : ∀ i, P i ≠ 0) {u₀ b : ℝ} (hu₀ : 2 ≤ u₀) (hb : 0 ≤ b) :
    (filteredGaussianSamplingCovariance N P u₀ b).trace = (N : ℝ) := by
  unfold filteredGaussianSamplingCovariance Matrix.trace
  have hDiag (i : Fin N) :
      Matrix.gram ℝ (fun i : Fin N => filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ))) i i = 1 := by
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq]
    exact filteredGaussianProcessL2_norm_sq (hP i)
      (hu₀.trans (le_add_of_nonneg_right (mul_nonneg hb (Nat.cast_nonneg _))))
  change (∑ i : Fin N, Matrix.gram ℝ
    (fun i : Fin N => filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ))) i i) = (N : ℝ)
  simp only [hDiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem filteredGaussian_grid_product_power_moment (k : ℕ) {s : ℝ} (hs : -1 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 →
      Integrable (fun sample => ∏ i : Fin N,
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ^ s) gaussianCoefficientMeasure ∧
      (∫ sample, ∏ i : Fin N,
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ^ s ∂gaussianCoefficientMeasure) ≤
      ((Real.sqrt (((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) ^ N))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹) ^ N) *
        ((1 / (2 * (N : ℝ))) ^ (-(s + 1) / 2) * Real.Gamma ((s + 1) / 2)) ^ N := by
  obtain ⟨c, hc, hDet⟩ := filteredGaussianSamplingCovariance_positive_determinant k
  refine ⟨c, hc, ?_⟩
  intro N hN P hP hDegree u₀ b hu₀ hb hb₁
  obtain ⟨hC, hD⟩ := hDet N P hP hDegree u₀ b hu₀ hb hb₁
  have hPositive : 0 < ((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) ^ N := by positivity
  have hTrace := filteredGaussianSamplingCovariance_trace N P hP hu₀ hb.le
  have hMoment := gaussian_absolute_product_power_moment hC hPositive hD
    (Nat.cast_pos.mpr hN) hTrace.le hs
  let F (sample : ℕ → ℝ) (i : Fin N) := filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) sample
  let g (x : Fin N → ℝ) := ∏ i : Fin N, |x i| ^ s
  have hF : Measurable F := measurable_pi_lambda _ (fun i => filteredGaussianProcessL2_measurable (P i) _)
  have hg : Measurable g := Finset.measurable_prod _
    (fun i _ => (measurable_pi_apply i).abs.pow measurable_const)
  have hLaw := filteredGaussianSampling_map_eq_density N P u₀ b hC
  have hMap : Integrable g (gaussianCoefficientMeasure.map F) := by rw [hLaw]; exact hMoment.1
  have hLp := hMap.comp_measurable hF
  have hAE :
      (fun sample => ∏ i : Fin N, |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ^ s) =ᵐ[gaussianCoefficientMeasure]
      g ∘ F := by
    filter_upwards [ae_all_iff.mpr (fun i : Fin N => filteredGaussianProcess_ae_eq_L2 (P i) (u₀ + b * (i.val : ℝ)))] with sample hsample
    exact prod_congr rfl (fun i _ => congrArg (fun x : ℝ => |x| ^ s) (hsample i))
  refine ⟨hLp.congr hAE.symm, ?_⟩
  rw [integral_congr_ae hAE]
  simp only [Function.comp_apply]
  rw [← integral_map hF.aemeasurable hg.aestronglyMeasurable, hLaw]
  simpa only [Fintype.card_fin] using hMoment.2

end KacFiniteMomentLimitSet
