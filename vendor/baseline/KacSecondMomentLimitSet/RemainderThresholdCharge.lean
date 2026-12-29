import KacSecondMomentLimitSet.VariableThresholdKernelSum
import KacSecondMomentLimitSet.WeightedRemainderEnvelope
import KacFiniteMomentLimitSet.MicrocellFilterCharging

set_option autoImplicit false

open Finset Filter KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

theorem remainder_threshold_charge {L : ℝ} (hL : 0 < L) :
    ∃ H₀ K dA : ℝ, 1 ≤ H₀ ∧ 0 < K ∧ 0 < dA ∧
      ∀ H ≥ H₀, ∀ (S : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) (c : ℝ) (J : Finset ℕ),
        0 < c → (∀ r ∈ S, H ≤ h r) →
        (∑ r ∈ S.filter (fun r => Real.exp (-(h r) / 32) <
          highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r)), h r) ≤
            K * (J.card : ℝ) * Real.exp (-dA * H) := by
  classical
  obtain ⟨H₀, K₀, dA, hH₀, hK₀, hdA, hSum⟩ :=
    variable_threshold_kernel_sum (by norm_num : (0 : ℝ) < 1 / 16)
  let K := 4 * L * K₀
  refine ⟨H₀, K, dA, hH₀, by dsimp only [K]; positivity, hdA, ?_⟩
  intro H hH S h c J hc hMin
  have hHOne : 1 ≤ H := hH₀.trans hH
  have hhPos (r : Bool × ℕ) (hr : r ∈ S) : 0 < h r :=
    zero_lt_one.trans_le (hHOne.trans (hMin r hr))
  have hEach (i : ℕ) :
      (∑ r ∈ S, (h r) ^ 2 * Real.exp (-((h r) / 16) *
        (1 + |Real.log ((c / (2 : ℝ) ^ r.2) * ((i : ℝ) + 1) / (h r))|))) ≤
          K₀ * Real.exp (-dA * H) := by
    calc
      _ = ∑ r ∈ S, (h r) ^ 2 * Real.exp (-(1 / 16 : ℝ) * h r *
          (1 + |(Real.log ((i : ℝ) + 1) + Real.log c) - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [microcell_filter_log_coordinate i r hc (hhPos r hr)]
        exact congrArg (fun z : ℝ => (h r) ^ 2 * Real.exp z) (by ring)
      _ ≤ _ := hSum H hH S h (Real.log ((i : ℝ) + 1) + Real.log c) hMin
  have hTotal : (∑ r ∈ S, h r * Real.exp ((h r) / 32) *
      highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r)) ≤
        K * (J.card : ℝ) * Real.exp (-dA * H) := by
    calc
      _ ≤ ∑ r ∈ S, (4 * L) * ∑ i ∈ J, (h r) ^ 2 *
          Real.exp (-((h r) / 16) * (1 + |Real.log ((c / (2 : ℝ) ^ r.2) * ((i : ℝ) + 1) / (h r))|)) :=
        Finset.sum_le_sum (fun r hr => weighted_remainder_envelope_le hL.le (hHOne.trans (hMin r hr)) J)
      _ = (4 * L) * ∑ i ∈ J, ∑ r ∈ S, (h r) ^ 2 *
          Real.exp (-((h r) / 16) * (1 + |Real.log ((c / (2 : ℝ) ^ r.2) * ((i : ℝ) + 1) / (h r))|)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (4 * L) * ∑ _i ∈ J, K₀ * Real.exp (-dA * H) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hEach i)) (by positivity)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp only [K]; ring
  calc
    _ ≤ ∑ r ∈ S.filter (fun r => Real.exp (-(h r) / 32) <
        highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r)),
        h r * Real.exp ((h r) / 32) * highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrS := (Finset.mem_filter.mp hr).1
      have hBad := (Finset.mem_filter.mp hr).2.le
      have hFactor : 1 ≤ Real.exp ((h r) / 32) * highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r) := by
        calc
          _ = Real.exp ((h r) / 32) * Real.exp (-(h r) / 32) := by
            rw [← Real.exp_add, show (h r) / 32 + (-(h r) / 32) = 0 by ring, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left hBad (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_left hFactor (hhPos r hrS).le
      simpa only [mul_one, mul_assoc] using h
    _ ≤ ∑ r ∈ S, h r * Real.exp ((h r) / 32) * highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun r hr _hnot => mul_nonneg (mul_nonneg (hhPos r hr).le (Real.exp_pos _).le)
          (highKernelRemainderEnvelope_nonnegative hL.le (hhPos r hr).le J _))
    _ ≤ _ := hTotal

theorem eventually_small_remainder_threshold_mass {L B δ : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ ∀ (S : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ)
      (c T : ℝ) (J : Finset ℕ), 0 < c → 0 ≤ T → (∀ r ∈ S, H ≤ h r) →
      (J.card : ℝ) ≤ B * T →
      (∑ r ∈ S.filter (fun r => Real.exp (-(h r) / 32) <
        highKernelRemainderEnvelope L J (c / (2 : ℝ) ^ r.2) (h r)), h r) ≤ δ * T := by
  obtain ⟨H₀, K, dA, hH₀, hK, hdA, hCharge⟩ := remainder_threshold_charge hL
  obtain ⟨Hd, _hHd, hDom⟩ := exists_exp_dominates_shifted_power
    (div_nonneg (mul_nonneg hK.le hB) hδ.le) hdA 0
  filter_upwards [eventually_ge_atTop H₀, eventually_ge_atTop Hd] with H hH hHd
  have hSmall : K * B * Real.exp (-dA * H) ≤ δ := by
    have h := hDom H hHd
    simp only [pow_zero, mul_one] at h
    have h' := (div_le_iff₀ hδ).mp h
    rw [show -dA * H = -(dA * H) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith only [h'])
  refine ⟨hH₀.trans hH, ?_⟩
  intro S h c T J hc hT hMin hCard
  calc
    _ ≤ K * (J.card : ℝ) * Real.exp (-dA * H) := hCharge H hH S h c J hc hMin
    _ ≤ K * (B * T) * Real.exp (-dA * H) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard hK.le) (Real.exp_pos _).le
    _ = (K * B * Real.exp (-dA * H)) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hT

end KacSecondMomentLimitSet
