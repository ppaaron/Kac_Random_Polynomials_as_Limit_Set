import KacFiniteMomentLimitSet.PrincipalCoercivity
import KacFiniteMomentLimitSet.FilteredNegativeProductMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Matrix

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianSubgridCovariance {N m : ℕ} (e : Fin m → Fin N)
    (P : ℝ[X]) (u₀ b : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (filteredGaussianSamplingCovariance N (fun _ => P) u₀ b).submatrix e e

theorem filteredGaussianSubgridCovariance_positive_determinant (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N m : ℕ, ∀ e : Fin m → Fin N, Function.Injective e →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u₀ b : ℝ, 2 ≤ u₀ → 0 < b → b ≤ 1 →
      (filteredGaussianSubgridCovariance e P u₀ b).PosDef ∧
        (((c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))) ^ m ≤
          (filteredGaussianSubgridCovariance e P u₀ b).det) := by
  obtain ⟨c, C, hc, _, hBounds⟩ := filteredGaussianSamplingCovariance_bounds k
  refine ⟨c, hc, ?_⟩
  intro N m e he P hP hDegree u₀ b hu₀ hb hb₁
  have hHermitian := (Matrix.isHermitian_gram ℝ
    (fun i : Fin N => filteredGaussianProcessL2 P (u₀ + b * (i.val : ℝ)))).submatrix e
  have hLower := fun v : Fin m → ℝ => real_hermitian_principal_quadratic_lower
    (Matrix.isHermitian_gram ℝ (fun i : Fin N => filteredGaussianProcessL2 P (u₀ + b * (i.val : ℝ))))
    (fun v => (hBounds N (fun _ => P) (fun _ => hP) (fun _ => hDegree) u₀ b hu₀ hb hb₁ v).1) e he v
  have hPositive : 0 < (c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b)) := by positivity
  refine ⟨real_matrix_posDef_of_quadratic_lower hHermitian hPositive hLower, ?_⟩
  simpa only [Fintype.card_fin] using
    real_hermitian_determinant_lower_of_quadratic hHermitian hPositive.le hLower

theorem filteredGaussianSubgridCovariance_trace {N m : ℕ} (e : Fin m → Fin N)
    {P : ℝ[X]} (hP : P ≠ 0) {u₀ b : ℝ} (hu₀ : 2 ≤ u₀) (hb : 0 ≤ b) :
    (filteredGaussianSubgridCovariance e P u₀ b).trace = (m : ℝ) := by
  have hDiag (i : Fin m) : filteredGaussianSubgridCovariance e P u₀ b i i = 1 := by
    change Matrix.gram ℝ (fun j : Fin N => filteredGaussianProcessL2 P (u₀ + b * (j.val : ℝ))) (e i) (e i) = 1
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq]
    exact filteredGaussianProcessL2_norm_sq hP
      (hu₀.trans (le_add_of_nonneg_right (mul_nonneg hb (Nat.cast_nonneg _))))
  change (∑ i : Fin m, filteredGaussianSubgridCovariance e P u₀ b i i) = (m : ℝ)
  simp only [hDiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem filteredGaussianSubgrid_map_eq_density {N m : ℕ} (e : Fin m → Fin N)
    (P : ℝ[X]) (u₀ b : ℝ) (hC : (filteredGaussianSubgridCovariance e P u₀ b).PosDef) :
    gaussianCoefficientMeasure.map (fun (sample : ℕ → ℝ) (i : Fin m) =>
      filteredGaussianProcessL2 P (u₀ + b * ((e i).val : ℝ)) sample) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun x => ENNReal.ofReal (centeredGaussianPDF (filteredGaussianSubgridCovariance e P u₀ b) x)) := by
  exact (gaussian_centered_vector_map_eq_multivariate
    (filteredGaussianProcessL2_finiteJoint (fun _ => P) (fun i => u₀ + b * ((e i).val : ℝ)))
    (fun i => filteredGaussianProcessL2_mean P _) hC.posSemidef
    (fun i j => (filteredGaussianSamplingCovariance_entry N (fun _ => P) u₀ b (e i) (e j)).symm)).trans
      (multivariateGaussian_zero_map_eq_centeredGaussianPDF hC)

end KacFiniteMomentLimitSet
