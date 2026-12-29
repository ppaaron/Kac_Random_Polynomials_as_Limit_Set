import KacFiniteMomentLimitSet.PolynomialGaussianAnalytic

set_option autoImplicit false

open Polynomial Set Metric KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem filteredComplexPowerSeries_hasDerivAt (sample : ℕ → ℝ)
    (hSum : ∀ P : ℝ[X], ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖P.eval (n : ℝ) * sample n‖ * r ^ n))
    (P : ℝ[X]) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (filteredComplexPowerSeries P sample)
      (∑' n : ℕ, ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) * (n : ℂ) * z ^ (n - 1)) z := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr : 0 < r := by dsimp only [r]; linarith only [norm_nonneg z]
  have hr₁ : r < 1 := by dsimp only [r]; linarith only [hz]
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith only [hz]
  have hMajorant : Summable (fun n : ℕ => ‖P.eval (n : ℝ) * sample n‖ * (n : ℝ) * r ^ (n - 1)) := by
    apply ((hSum (P * X) r hr.le hr₁).div_const r).congr
    intro n
    have hCoeff : ‖(P * X).eval (n : ℝ) * sample n‖ = ‖P.eval (n : ℝ) * sample n‖ * (n : ℝ) := by
      rw [eval_mul, eval_X, show P.eval (n : ℝ) * (n : ℝ) * sample n = (P.eval (n : ℝ) * sample n) * (n : ℝ) by ring,
        norm_mul, Real.norm_eq_abs (n : ℝ), abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hCoeff]
    by_cases hn : n = 0
    · subst n; simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    · have hn₁ : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
      rw [show r ^ n = r ^ (n - 1) * r by conv_lhs => rw [← hn₁, pow_succ]]
      field_simp
  have hValue : Summable (fun n : ℕ => ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) * z ^ n) := by
    apply Summable.of_norm
    simpa only [norm_mul, Complex.norm_real, norm_pow] using hSum P ‖z‖ (norm_nonneg _) hz
  unfold filteredComplexPowerSeries gaussianComplexPowerSeries
  apply hasDerivAt_tsum_of_isPreconnected (y₀ := z) (y := z)
    (g := fun (n : ℕ) (w : ℂ) => ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) * w ^ n)
    (g' := fun (n : ℕ) (w : ℂ) => ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) * (n : ℂ) * w ^ (n - 1))
    hMajorant isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
  · intro n w _
    convert ((hasDerivAt_id w).pow n).const_mul ((P.eval (n : ℝ) * sample n : ℝ) : ℂ) using 1
    dsimp only [id_eq]
    ring
  · intro n w hw
    have hw' : ‖w‖ ≤ r := (by simpa only [mem_ball, dist_zero_right] using hw : ‖w‖ < r).le
    simp only [norm_mul, Complex.norm_real, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' _)
      (by positivity)
  · simpa only [mem_ball, dist_zero_right] using hzr
  · exact hValue
  · simpa only [mem_ball, dist_zero_right] using hzr

theorem filteredComplexPowerSeries_euler (sample : ℕ → ℝ)
    (hSum : ∀ P : ℝ[X], ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => ‖P.eval (n : ℝ) * sample n‖ * r ^ n))
    (P : ℝ[X]) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (filteredComplexPowerSeries P sample) z = filteredComplexPowerSeries (P * X) sample z := by
  rw [(filteredComplexPowerSeries_hasDerivAt sample hSum P hz).deriv]
  unfold filteredComplexPowerSeries gaussianComplexPowerSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only
  rw [eval_mul, eval_X]
  push_cast
  by_cases hn : n = 0
  · subst n; simp only [Nat.cast_zero, mul_zero, zero_mul]
  · have hn₁ : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
    rw [show z ^ n = z ^ (n - 1) * z by conv_lhs => rw [← hn₁, pow_succ]]
    ring

end KacFiniteMomentLimitSet
