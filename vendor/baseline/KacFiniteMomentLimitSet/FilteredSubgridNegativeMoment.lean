import KacFiniteMomentLimitSet.FilteredSubgridCovariance
import KacFiniteMomentLimitSet.NegativeQuarterMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Matrix Finset

namespace KacFiniteMomentLimitSet

theorem filteredGaussian_subgrid_negative_quarter_moment (k : ℕ) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ N m : ℕ, 0 < m → ∀ e : Fin m → Fin N, Function.Injective e →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u₀ : ℝ, 2 ≤ u₀ →
      Integrable (fun sample => ∏ i : Fin m,
        |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample| ^ (-(1 / 4 : ℝ))) gaussianCoefficientMeasure ∧
      (∫ sample, ∏ i : Fin m,
        |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample| ^ (-(1 / 4 : ℝ)) ∂gaussianCoefficientMeasure) ≤
          (K * (m : ℝ)) ^ m := by
  obtain ⟨c, hc, hDet⟩ := filteredGaussianSubgridCovariance_positive_determinant k
  let ell : ℝ := (c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))
  have hell : 0 < ell := by dsimp only [ell]; positivity
  let K : ℝ := (Real.sqrt ell)⁻¹ * 2 * Real.Gamma (3 / 8 : ℝ)
  have hK : 0 < K := mul_pos (by dsimp only [ell]; positivity) (Real.Gamma_pos_of_pos (by norm_num))
  refine ⟨K, hK, ?_⟩
  intro N m hm e he P hP hDegree u₀ hu₀
  obtain ⟨hC, hD⟩ := hDet N m e he P hP hDegree u₀ b hu₀ hb hb₁
  have hTrace := filteredGaussianSubgridCovariance_trace e hP hu₀ hb.le
  have hMoment := gaussian_absolute_product_power_moment hC (pow_pos hell m) hD
    (Nat.cast_pos.mpr hm) hTrace.le (s := -(1 / 4 : ℝ)) (by norm_num)
  norm_num only [show (-(1 / 4 : ℝ) + 1) / 2 = (3 / 8 : ℝ) by norm_num,
    show -(-(1 / 4 : ℝ) + 1) / 2 = -(3 / 8 : ℝ) by norm_num, Fintype.card_fin] at hMoment
  let F (sample : ℕ → ℝ) (i : Fin m) := filteredGaussianProcessL2 P (u₀ + b * ((e i).val : ℝ)) sample
  let g (x : Fin m → ℝ) := ∏ i : Fin m, |x i| ^ (-(1 / 4 : ℝ))
  have hF : Measurable F := measurable_pi_lambda _ (fun i => filteredGaussianProcessL2_measurable P _)
  have hg : Measurable g := Finset.measurable_prod _
    (fun i _ => (measurable_pi_apply i).abs.pow measurable_const)
  have hLaw := filteredGaussianSubgrid_map_eq_density e P u₀ b hC
  have hMap : Integrable g (gaussianCoefficientMeasure.map F) := by rw [hLaw]; exact hMoment.1
  have hLp := hMap.comp_measurable hF
  have hAE :
      (fun sample => ∏ i : Fin m, |filteredGaussianProcess P (u₀ + b * ((e i).val : ℝ)) sample| ^ (-(1 / 4 : ℝ)))
        =ᵐ[gaussianCoefficientMeasure] g ∘ F := by
    filter_upwards [ae_all_iff.mpr (fun i : Fin m => filteredGaussianProcess_ae_eq_L2 P (u₀ + b * ((e i).val : ℝ)))]
      with sample hsample
    exact prod_congr rfl (fun i _ => congrArg (fun x : ℝ => |x| ^ (-(1 / 4 : ℝ))) (hsample i))
  refine ⟨hLp.congr hAE.symm, ?_⟩
  rw [integral_congr_ae hAE]
  simp only [Function.comp_apply]
  rw [← integral_map hF.aemeasurable hg.aestronglyMeasurable, hLaw]
  exact hMoment.2.trans (negative_quarter_density_factor_bound hell hm)

end KacFiniteMomentLimitSet
