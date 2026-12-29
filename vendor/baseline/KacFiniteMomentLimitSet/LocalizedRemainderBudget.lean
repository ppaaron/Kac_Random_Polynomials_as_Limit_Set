import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem exp_neg_distance_le_weight_ratio {v t d : ℝ}
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hd : 1 ≤ d) :
    Real.exp (-d * |v - t|) ≤ (1 + v) / (1 + t) := by
  have hDist := neg_le_abs (v - t)
  have hExp := Real.add_one_le_exp |v - t|
  have hProduct : 1 + t ≤ (1 + v) * Real.exp |v - t| := by
    have h := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 1 + v by linarith only [hv])
    have hVDist := mul_nonneg hv (abs_nonneg (v - t))
    nlinarith only [hDist, h, hVDist]
  have hDecay : Real.exp (-d * |v - t|) ≤ Real.exp (-|v - t|) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hd (abs_nonneg (v - t))
    nlinarith only [h]
  apply hDecay.trans
  apply (le_div_iff₀ (by linarith only [ht] : 0 < 1 + t)).mpr
  calc
    _ ≤ Real.exp (-|v - t|) * ((1 + v) * Real.exp |v - t|) :=
      mul_le_mul_of_nonneg_left hProduct (Real.exp_pos _).le
    _ = 1 + v := by rw [mul_left_comm, ← Real.exp_add]; simp

theorem localized_finite_sum_bound
    {ι E : Type*} [NormedAddCommGroup E] (J : Finset ι) (Y : ι → E) (v : ι → ℝ)
    {K d t : ℝ} (hK : 0 ≤ K) (hd : 1 ≤ d) (ht : 0 ≤ t)
    (hv : ∀ i ∈ J, 0 ≤ v i)
    (hNorm : ∀ i ∈ J, ‖Y i‖ ≤ K * Real.exp (-d * (1 + |v i - t|))) :
    ‖∑ i ∈ J, Y i‖ ≤ K * Real.exp (-d) / (1 + t) * (∑ i ∈ J, (1 + v i)) := by
  calc
    _ ≤ ∑ i ∈ J, ‖Y i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ J, K * Real.exp (-d) / (1 + t) * (1 + v i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := exp_neg_distance_le_weight_ratio (hv i hi) ht hd
      calc
        _ ≤ K * Real.exp (-d * (1 + |v i - t|)) := hNorm i hi
        _ = K * Real.exp (-d) * Real.exp (-d * |v i - t|) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 1
          ring
        _ ≤ K * Real.exp (-d) * ((1 + v i) / (1 + t)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hK (Real.exp_pos _).le)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem localized_filtered_outlier_remainder
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) (a : ι → ℝ) (V : ι → E) (R ℓ v : ι → ℝ)
    {L c h C t : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hDecay : 1 ≤ (c / 2) * h)
    (ht : 0 ≤ t) (hv : ∀ i ∈ J, 0 ≤ v i) (hR : ∀ i ∈ J, 0 ≤ R i)
    (hAmp : ∀ i ∈ J, |a i| ≤ L * R i * Real.exp (ℓ i))
    (hKernel : ∀ i ∈ J, R i * ‖V i‖ ≤ h ^ C * Real.exp (-c * h * (1 + |v i - t|)))
    (hRemoved : ∀ i ∈ J, ℓ i ≤ (c / 2) * h * (1 + |v i - t|)) :
    ‖∑ i ∈ J, a i • V i‖ ≤
      (L * h ^ C) * Real.exp (-((c / 2) * h)) / (1 + t) * (∑ i ∈ J, (1 + v i)) := by
  apply localized_finite_sum_bound J (fun i => a i • V i) v
    (mul_nonneg hL (Real.rpow_nonneg hh C)) hDecay ht hv
  intro i hi
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (L * R i * Real.exp (ℓ i)) * ‖V i‖ := mul_le_mul_of_nonneg_right (hAmp i hi) (norm_nonneg _)
    _ = (L * Real.exp (ℓ i)) * (R i * ‖V i‖) := by ring
    _ ≤ (L * Real.exp (ℓ i)) * (h ^ C * Real.exp (-c * h * (1 + |v i - t|))) :=
      mul_le_mul_of_nonneg_left (hKernel i hi) (mul_nonneg hL (Real.exp_pos _).le)
    _ = (L * h ^ C) * Real.exp (ℓ i - c * h * (1 + |v i - t|)) := by
      rw [show ℓ i - c * h * (1 + |v i - t|) = ℓ i + (-c * h * (1 + |v i - t|)) by ring, Real.exp_add]
      ring
    _ ≤ (L * h ^ C) * Real.exp (-((c / 2) * h) * (1 + |v i - t|)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (Real.rpow_nonneg hh C))
      apply Real.exp_le_exp.mpr
      linarith only [hRemoved i hi]

end KacFiniteMomentLimitSet
