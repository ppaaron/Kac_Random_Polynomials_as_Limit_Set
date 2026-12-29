import KacFiniteMomentLimitSet.FilteredNegativeProductMoment

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem real_sqrt_nat_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp only [pow_zero, Real.sqrt_one]
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

theorem negative_quarter_trace_factor {N : ℕ} (hN : 0 < N) :
    (1 / (2 * (N : ℝ))) ^ (-(3 / 8 : ℝ)) ≤ 2 * (N : ℝ) := by
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hBase : 0 ≤ 2 * (N : ℝ) := by positivity
  have hEq : (1 / (2 * (N : ℝ))) ^ (-(3 / 8 : ℝ)) = (2 * (N : ℝ)) ^ (3 / 8 : ℝ) := by
    rw [one_div, Real.inv_rpow hBase, ← Real.rpow_neg hBase]
    congr 1
    norm_num
  rw [hEq]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by linarith only [hN₁] : 1 ≤ 2 * (N : ℝ)) (by norm_num : (3 / 8 : ℝ) ≤ 1)

theorem negative_quarter_density_factor_bound {ell : ℝ} (hell : 0 < ell) {N : ℕ} (hN : 0 < N) :
    ((Real.sqrt (ell ^ N))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹) ^ N) *
        ((1 / (2 * (N : ℝ))) ^ (-(3 / 8 : ℝ)) * Real.Gamma (3 / 8 : ℝ)) ^ N ≤
      (((Real.sqrt ell)⁻¹ * 2 * Real.Gamma (3 / 8 : ℝ)) * (N : ℝ)) ^ N := by
  have hPeak : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three]))
  have hGamma : 0 < Real.Gamma (3 / 8 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hRate := negative_quarter_trace_factor hN
  rw [real_sqrt_nat_power hell.le N, ← inv_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (Real.sqrt ell)⁻¹ * 1 *
        ((1 / (2 * (N : ℝ))) ^ (-(3 / 8 : ℝ)) * Real.Gamma (3 / 8 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPeak (by positivity)) (by positivity)
    _ ≤ (Real.sqrt ell)⁻¹ * 1 * ((2 * (N : ℝ)) * Real.Gamma (3 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRate hGamma.le) (by positivity)
    _ = _ := by ring

theorem filteredGaussian_grid_negative_quarter_moment (k : ℕ) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ P : Fin N → ℝ[X],
      (∀ i, P i ≠ 0) → (∀ i, (P i).natDegree ≤ k) → ∀ u₀ : ℝ, 2 ≤ u₀ →
      Integrable (fun sample => ∏ i : Fin N,
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ^ (-(1 / 4 : ℝ))) gaussianCoefficientMeasure ∧
      (∫ sample, ∏ i : Fin N,
        |filteredGaussianProcess (P i) (u₀ + b * (i.val : ℝ)) sample| ^ (-(1 / 4 : ℝ)) ∂gaussianCoefficientMeasure) ≤
          (K * (N : ℝ)) ^ N := by
  obtain ⟨c, hc, hMoment⟩ := filteredGaussian_grid_product_power_moment k (s := -(1 / 4 : ℝ)) (by norm_num)
  let ell : ℝ := (c / b) * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi ^ 2 / 2) / b))
  have hell : 0 < ell := by dsimp only [ell]; positivity
  let K : ℝ := (Real.sqrt ell)⁻¹ * 2 * Real.Gamma (3 / 8 : ℝ)
  have hK : 0 < K := mul_pos (by dsimp only [ell]; positivity) (Real.Gamma_pos_of_pos (by norm_num))
  refine ⟨K, hK, ?_⟩
  intro N hN P hP hDegree u₀ hu₀
  have h := hMoment N hN P hP hDegree u₀ b hu₀ hb hb₁
  norm_num only [show (-(1 / 4 : ℝ) + 1) / 2 = (3 / 8 : ℝ) by norm_num,
    show -(-(1 / 4 : ℝ) + 1) / 2 = -(3 / 8 : ℝ) by norm_num] at h
  exact ⟨h.1, h.2.trans (negative_quarter_density_factor_bound hell hN)⟩

end KacFiniteMomentLimitSet
