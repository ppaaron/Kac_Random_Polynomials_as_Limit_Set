import KacFiniteMomentLimitSet.CompactPolynomialJensen

set_option autoImplicit false

open Finset Set Metric KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem power_exponential_compact_envelope (k v : ℕ) {c : ℝ} (hc : 0 < c) :
    ((v : ℝ) + 1) ^ k * Real.exp (-2 * c * (v : ℝ)) ≤
      ((k.factorial : ℝ) / c ^ k * Real.exp c) * Real.exp (-c * (v : ℝ)) := by
  have hFac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h := Real.pow_div_factorial_le_exp (c * ((v : ℝ) + 1)) (by positivity) k
  rw [mul_pow, div_le_iff₀ hFac] at h
  have hPow : ((v : ℝ) + 1) ^ k ≤ Real.exp (c * ((v : ℝ) + 1)) * (k.factorial : ℝ) / c ^ k := by
    exact (le_div_iff₀ (pow_pos hc k)).mpr (by simpa only [mul_comm (c ^ k)] using h)
  calc
    _ ≤ (Real.exp (c * ((v : ℝ) + 1)) * (k.factorial : ℝ) / c ^ k) *
        Real.exp (-2 * c * (v : ℝ)) := mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / c ^ k) *
        (Real.exp (c * ((v : ℝ) + 1)) * Real.exp (-2 * c * (v : ℝ))) := by ring
    _ = _ := by
      rw [← Real.exp_add, show c * ((v : ℝ) + 1) + -2 * c * (v : ℝ) = c + -c * (v : ℝ) by ring, Real.exp_add]
      ring

theorem compact_polynomial_norm_from_envelope
    {ξ : ℕ → ℝ} {n k ℓ : ℕ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hCoeff : ∀ v ≤ n, |ξ v| ≤ C * ((v : ℝ) + 1) ^ k * ((v + ℓ).choose ℓ : ℝ)) :
    ∀ z : ℂ, z ∈ Metric.sphere 0 (Real.exp (-2 * c)) →
      ‖kacComplexEval ξ n z‖ ≤
        (C * ((k.factorial : ℝ) / c ^ k * Real.exp c)) / (1 - Real.exp (-c)) ^ (ℓ + 1) := by
  intro z hz
  have hzNorm : ‖z‖ = Real.exp (-2 * c) := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hq : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hSum := hasSum_choose_mul_geometric_of_norm_lt_one ℓ hq
  let K := C * ((k.factorial : ℝ) / c ^ k * Real.exp c)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  unfold kacComplexEval
  calc
    _ ≤ ∑ v ∈ Finset.range (n + 1), ‖(ξ v : ℂ) * z ^ v‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ Finset.range (n + 1), K * (((v + ℓ).choose ℓ : ℝ) * Real.exp (-c) ^ v) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hzNorm]
      have hPow : Real.exp (-2 * c) ^ v = Real.exp (-2 * c * (v : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hPow]
      have hOne := mul_le_mul_of_nonneg_right (hCoeff v (Nat.le_of_lt_succ (Finset.mem_range.mp hv)))
        (Real.exp_pos (-2 * c * (v : ℝ))).le
      have hTwo := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (power_exponential_compact_envelope k v hc) (Nat.cast_nonneg ((v + ℓ).choose ℓ))) hC.le
      have hExp : Real.exp (-c * (v : ℝ)) = Real.exp (-c) ^ v := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hExp] at hTwo
      dsimp only [K]
      nlinarith only [hOne, hTwo]
    _ ≤ _ := by
      have h := (hSum.mul_left K).summable.sum_le_tsum (Finset.range (n + 1)) (fun _ _ => by positivity)
      rw [(hSum.mul_left K).tsum_eq] at h
      simpa only [mul_one_div, K] using h

theorem compact_root_bound_from_coefficient_envelope
    {ξ : ℕ → ℝ} {n k ℓ : ℕ} {C c r : ℝ}
    (hξ : ξ 0 = 1) (hC : 0 < C) (hc : 0 < c) (hr : 0 < r) (hrR : r < Real.exp (-2 * c))
    (hCoeff : ∀ v ≤ n, |ξ v| ≤ C * ((v : ℝ) + 1) ^ k * ((v + ℓ).choose ℓ : ℝ)) :
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤
      (Real.log C + Real.log (k.factorial : ℝ) - (k : ℝ) * Real.log c + c +
        ((ℓ : ℝ) + 1) * (-Real.log (1 - Real.exp (-c)))) / (-Real.log (r / Real.exp (-2 * c))) := by
  have hGap : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hFac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hM : 0 < (C * ((k.factorial : ℝ) / c ^ k * Real.exp c)) /
      (1 - Real.exp (-c)) ^ (ℓ + 1) := by positivity
  have h := normalized_compact_polynomial_root_count hξ hM hr hrR
    (compact_polynomial_norm_from_envelope hC hc hCoeff)
  have hLog : Real.log ((C * ((k.factorial : ℝ) / c ^ k * Real.exp c)) /
      (1 - Real.exp (-c)) ^ (ℓ + 1)) =
      Real.log C + Real.log (k.factorial : ℝ) - (k : ℝ) * Real.log c + c +
        ((ℓ : ℝ) + 1) * (-Real.log (1 - Real.exp (-c))) := by
    rw [Real.log_div (by positivity) (pow_ne_zero _ hGap.ne'), Real.log_mul hC.ne' (by positivity),
      Real.log_mul (div_ne_zero hFac.ne' (pow_ne_zero _ hc.ne')) (Real.exp_ne_zero _),
      Real.log_div hFac.ne' (pow_ne_zero _ hc.ne'), Real.log_pow, Real.log_exp, Real.log_pow]
    push_cast
    ring
  rwa [hLog] at h

theorem log_factorial_le_entropy (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) := by
  have hFac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hBound : (k.factorial : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have h := k.factorial_le_pow
    exact (Nat.cast_le.mpr h).trans (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ k) k)
  simpa only [Real.log_pow] using Real.log_le_log hFac hBound

end KacFiniteMomentLimitSet
