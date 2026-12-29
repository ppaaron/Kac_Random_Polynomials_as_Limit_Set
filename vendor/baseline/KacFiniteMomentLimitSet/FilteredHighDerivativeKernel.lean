import KacFiniteMomentLimitSet.FilteredLogJetScale
import KacFiniteMomentLimitSet.FiniteExponentFilterBounds

set_option autoImplicit false

open Polynomial KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def shortLogDerivativeFactor (t : ℝ) (h q : ℕ) (S : ℝ) : ℝ :=
  (t / 1024) ^ (h - q) / (((h - q).factorial : ℝ) * S)

noncomputable def filteredHighDerivativeKernel (E F : Finset ℕ) (t : ℝ) (h q i : ℕ) (z : ℂ) : ℂ :=
  (((finiteExponentFilter E).eval (i : ℝ) * (i : ℝ) ^ h *
    shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q) : ℝ) : ℂ) *
      Complex.exp (-(i : ℂ) * z)

theorem shortLogDerivativeFactor_pos {t S : ℝ} (ht : 0 < t) (hS : 0 < S) (h q : ℕ) :
    0 < shortLogDerivativeFactor t h q S := by
  unfold shortLogDerivativeFactor
  positivity

theorem filteredHighDerivativeKernel_analytic (E F : Finset ℕ) (t : ℝ) (h q i : ℕ) :
    AnalyticOnNhd ℂ (filteredHighDerivativeKernel E F t h q i) Set.univ := by
  intro z _
  unfold filteredHighDerivativeKernel
  exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)

theorem filteredHighDerivativeKernel_measurable (E F : Finset ℕ) (t : ℝ) (h q i : ℕ) :
    Measurable (filteredHighDerivativeKernel E F t h q i) := by
  unfold filteredHighDerivativeKernel
  fun_prop

theorem filteredHighDerivativeKernel_norm
    (E F : Finset ℕ) {t : ℝ} (ht : 0 < t) (h q i : ℕ)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q) (z : ℂ) :
    ‖filteredHighDerivativeKernel E F t h q i z‖ =
      |(finiteExponentFilter E).eval (i : ℝ)| * (i : ℝ) ^ h *
        shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q) *
          Real.exp (-z.re * (i : ℝ)) := by
  have hFactor := shortLogDerivativeFactor_pos ht hS h q
  have hRe : (-(i : ℂ) * z).re = -z.re * (i : ℝ) := by simp; ring
  have hPow : 0 ≤ (i : ℝ) ^ h := pow_nonneg (Nat.cast_nonneg i) h
  rw [filteredHighDerivativeKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hRe]
  simp only [abs_mul, abs_of_nonneg hPow, abs_of_pos hFactor]

theorem filteredHighDerivativeKernel_growth_bound
    (E F : Finset ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (h q i : ℕ)
    (hS : 0 < filteredLogDerivativeScale (finiteExponentFilter E) F t q)
    (hSlope : (E.card : ℝ) / R ≤ t / 8) (z : ℂ) (hz : 7 * t / 8 ≤ z.re) :
    ‖filteredHighDerivativeKernel E F t h q i z‖ ≤
      filterAmplitudeScale E R *
        shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q) *
          kacLogDerivativeWeight (3 * t / 4) h i := by
  have hFactor := shortLogDerivativeFactor_pos ht hS h q
  have hFilter := finiteExponentFilter_global_exponential_growth E hR (Nat.cast_nonneg i)
  rw [← mul_div_assoc] at hFilter
  have hExp : (E.card : ℝ) * (i : ℝ) / R - z.re * (i : ℝ) ≤ -(3 * t / 4) * (i : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hSlope (Nat.cast_nonneg i)
    have h' := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg i)
    rw [div_mul_eq_mul_div] at h
    nlinarith only [h, h']
  rw [filteredHighDerivativeKernel_norm E F ht h q i hS]
  calc
    _ ≤ (filterAmplitudeScale E R * Real.exp ((E.card : ℝ) * (i : ℝ) / R)) * (i : ℝ) ^ h *
        shortLogDerivativeFactor t h q (filteredLogDerivativeScale (finiteExponentFilter E) F t q) *
          Real.exp (-z.re * (i : ℝ)) := by
      gcongr
    _ = (filterAmplitudeScale E R * shortLogDerivativeFactor t h q
        (filteredLogDerivativeScale (finiteExponentFilter E) F t q) * (i : ℝ) ^ h) *
          Real.exp ((E.card : ℝ) * (i : ℝ) / R - z.re * (i : ℝ)) := by
      rw [show (E.card : ℝ) * (i : ℝ) / R - z.re * (i : ℝ) =
        (E.card : ℝ) * (i : ℝ) / R + (-z.re * (i : ℝ)) by ring, Real.exp_add]
      ring
    _ ≤ (filterAmplitudeScale E R * shortLogDerivativeFactor t h q
        (filteredLogDerivativeScale (finiteExponentFilter E) F t q) * (i : ℝ) ^ h) *
          Real.exp (-(3 * t / 4) * (i : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by
        have hA := filterAmplitudeScale_pos E hR
        positivity)
    _ = _ := by unfold kacLogDerivativeWeight; ring

theorem sqrt_nat_succ_le_scaled_exponential {t : ℝ} (ht : 0 < t) (htOne : t ≤ 1) (i : ℕ) :
    Real.sqrt ((i : ℝ) + 1) ≤ Real.sqrt (2 / t) * Real.exp (t * (i : ℝ) / 4) := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1), mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 / t)]
  have hExp := Real.add_one_le_exp (t * (i : ℝ) / 2)
  have hPoint : t * ((i : ℝ) + 1) ≤ 2 * Real.exp (t * (i : ℝ) / 2) := by
    nlinarith only [htOne, hExp]
  calc
    _ ≤ (2 / t) * Real.exp (t * (i : ℝ) / 2) := by
      calc
        _ ≤ (2 * Real.exp (t * (i : ℝ) / 2)) / t :=
          (le_div_iff₀ ht).mpr (by nlinarith only [hPoint])
        _ = _ := by ring
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      apply congrArg Real.exp
      ring

end KacFiniteMomentLimitSet
