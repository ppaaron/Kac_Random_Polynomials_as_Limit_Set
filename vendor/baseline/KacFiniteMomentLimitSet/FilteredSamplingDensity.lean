import KacFiniteMomentLimitSet.FilteredSamplingCovariance
import KacLimitSet2611.GaussianSeparatedSmallBall
import KacFiniteMomentLimitSet.PolynomialGaussianAnalytic

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Matrix Finset

namespace KacFiniteMomentLimitSet

theorem filteredGaussianSampling_map_eq_density (N : ℕ) (P : Fin N → ℝ[X]) (u₀ b : ℝ)
    (hC : (filteredGaussianSamplingCovariance N P u₀ b).PosDef) :
    gaussianCoefficientMeasure.map (fun (sample : ℕ → ℝ) (i : Fin N) =>
      filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) sample) =
    (volume : Measure (Fin N → ℝ)).withDensity
      (fun x => ENNReal.ofReal (centeredGaussianPDF (filteredGaussianSamplingCovariance N P u₀ b) x)) := by
  exact (gaussian_centered_vector_map_eq_multivariate
    (filteredGaussianProcessL2_finiteJoint P (fun i => u₀ + b * (i.val : ℝ)))
    (fun i => filteredGaussianProcessL2_mean (P i) _) hC.posSemidef
    (fun i j => (filteredGaussianSamplingCovariance_entry N P u₀ b i j).symm)).trans
      (multivariateGaussian_zero_map_eq_centeredGaussianPDF hC)

theorem filteredGaussian_grid_small_box_bound (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) →
      ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 → ∀ ε : ℝ, 0 ≤ ε →
      gaussianCoefficientMeasure.real {sample | ∀ i : Fin N,
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ≤ ε} ≤
      ((Real.sqrt ((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b)))) ^ N)⁻¹ *
        (2 * ε) ^ N := by
  obtain ⟨c, hc, hDet⟩ := filteredGaussianSamplingCovariance_positive_determinant k
  refine ⟨c, hc, ?_⟩
  intro N P hP hDegree u₀ b hu₀ hb hb₁ ε hε
  obtain ⟨hC, hD⟩ := hDet N P hP hDegree u₀ b hu₀ hb hb₁
  let ell : ℝ := (c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))
  have hell : 0 < ell := by dsimp only [ell]; positivity
  have hSqrt : ((Real.sqrt ell) ^ N) ^ 2 ≤ (filteredGaussianSamplingCovariance N P u₀ b).det := by
    calc
      _ = (Real.sqrt ell ^ 2) ^ N := by rw [← pow_mul, ← pow_mul, Nat.mul_comm N 2]
      _ = ell ^ N := by rw [Real.sq_sqrt hell.le]
      _ ≤ _ := hD
  have hF : Measurable (fun (sample : ℕ → ℝ) (i : Fin N) => filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) sample) :=
    measurable_pi_lambda _ (fun i => filteredGaussianProcessL2_measurable (P i) _)
  have h := measureReal_small_box_of_centeredGaussianPDF hF hC
    (filteredGaussianSampling_map_eq_density N P u₀ b hC)
    (pow_pos (Real.sqrt_pos.mpr hell) N) hSqrt hε
  have hAE :
      {sample | ∀ i : Fin N, |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ≤ ε} =ᵐ[gaussianCoefficientMeasure]
      {sample | ∀ i : Fin N, |filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) sample| ≤ ε} := by
    filter_upwards [ae_all_iff.mpr (fun i : Fin N => filteredGaussianProcess_ae_eq_L2 (P i) (u₀ + b * (i.val : ℝ)))] with sample hsample
    apply propext
    change (∀ i : Fin N, |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ≤ ε) ↔
      (∀ i : Fin N, |filteredGaussianProcessL2 (P i) (u₀ + b * (i.val : ℝ)) sample| ≤ ε)
    exact forall_congr' (fun i => by rw [hsample i])
  rw [Measure.real, measure_congr hAE]
  simpa only [Fintype.card_fin] using h

end KacFiniteMomentLimitSet
