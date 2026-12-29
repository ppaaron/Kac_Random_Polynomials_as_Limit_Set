import KacSecondMomentLimitSet.GaussianPositiveIntervalBase
import KacSecondMomentLimitSet.GaussianPositiveIntervalProduct

set_option autoImplicit false

open MeasureTheory Set KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem gaussian_positive_interval_even_lower (N : ℕ) :
    (1/6 : ℝ)^(N+1) ≤
      gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 (2*((N+1 : ℕ) : ℝ))) := by
  induction N with
  | zero => simpa only [zero_add, Nat.cast_one, mul_one, pow_one] using gaussian_positive_interval_two_probability_lower
  | succ N ih =>
    let u : ℝ := 2*((N+1 : ℕ) : ℝ)
    have hu : 0 < u := by dsimp only [u]; positivity
    have hUnit : (1/6 : ℝ) ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval u (u+2)) := by
      have hTranslate := gaussian_positive_interval_translate_probability (by norm_num : (0 : ℝ) < 2) u
      rw [zero_add, add_comm 2 u] at hTranslate
      rw [hTranslate]
      exact gaussian_positive_interval_two_probability_lower
    calc
      (1/6 : ℝ)^(N+1+1) = (1/6 : ℝ)^(N+1)*(1/6) := pow_succ _ _
      _ ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 u) *
          gaussianCoefficientMeasure.real (gaussianPositiveInterval u (u+2)) :=
        mul_le_mul ih hUnit (by norm_num) measureReal_nonneg
      _ ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 (u+2)) :=
        gaussian_positive_interval_probability_product hu (by linarith)
      _ = _ := by
        congr 2
        dsimp only [u]
        push_cast
        ring

theorem gaussian_positive_interval_ceiling_lower {L : ℝ} (hL : 0 < L) :
    (1/6 : ℝ)^⌈L/2⌉₊ ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 L) := by
  let N : ℕ := ⌈L/2⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨M,hM⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hN)
  have hCover : L ≤ 2*(N : ℝ) := by
    have h := Nat.le_ceil (L/2)
    change L/2 ≤ (N : ℝ) at h
    linarith
  have hLarge : (1/6 : ℝ)^N ≤ gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 (2*(N : ℝ))) := by
    rw [hM]
    exact gaussian_positive_interval_even_lower M
  exact hLarge.trans (measureReal_mono (gaussianPositiveInterval_subset hCover))

theorem gaussian_persistence_exponential_lower {L : ℝ} (hL : 0 < L) :
    Real.exp (-Real.log 6 * (L/2+1)) ≤
      gaussianCoefficientMeasure.real (gaussianPositiveInterval 0 L) := by
  let N : ℕ := ⌈L/2⌉₊
  have hN : (N : ℝ) < L/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hLog : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hExp : (1/6 : ℝ)^N = Real.exp (-Real.log 6 * (N : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
    rw [one_div]
  calc
    _ ≤ Real.exp (-Real.log 6 * (N : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (1/6 : ℝ)^N := hExp.symm
    _ ≤ _ := gaussian_positive_interval_ceiling_lower hL

theorem gaussian_persistence_rate_lt_one : Real.log 6 / 2 < 1 := by
  have hTaylor := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
  norm_num [Finset.sum_range_succ] at hTaylor
  have hExp : (6 : ℝ) < Real.exp 2 := by linarith
  have hLog : Real.log 6 < 2 := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 6)).mpr hExp
  linarith

end KacSecondMomentLimitSet
