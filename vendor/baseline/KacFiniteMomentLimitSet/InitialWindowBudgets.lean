import KacFiniteMomentLimitSet.InitialWindowScales

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem tendsto_rounded_rpow_div_rpow {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    Tendsto (fun T : ℝ => (⌈T ^ a⌉₊ : ℝ) / T ^ b) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun T : ℝ => T ^ a / T ^ b + 1 / T ^ b) atTop (𝓝 0) := by
    simpa only [zero_add] using (tendsto_rpow_ratio_zero hab).add
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hb) : Tendsto (fun T : ℝ => (1 : ℝ) / T ^ b) atTop (𝓝 0))
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ (⌈T ^ a⌉₊ : ℝ) / T ^ b ∧
      (⌈T ^ a⌉₊ : ℝ) / T ^ b ≤ T ^ a / T ^ b + 1 / T ^ b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine ⟨by positivity, ?_⟩
    simpa only [add_div] using div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hT.le a)).le (Real.rpow_nonneg hT.le b)
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hUpper

theorem tendsto_initialWindow_filter_loss {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) :
    Tendsto (fun T : ℝ => (initialWindowOutlierCap A T : ℝ) *
      Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) / T ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
  let K := Real.exp 1 + ρ / 8 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hLimit : Tendsto (fun T : ℝ =>
      A * ((Real.log K + Real.log T) / T ^ (5 / 12 : ℝ)) +
        (Real.log K + Real.log T) / T ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_log_const_add_div_rpow (Real.log K) (by norm_num : (0 : ℝ) < 5 / 12)).const_mul A).add
        (tendsto_log_const_add_div_rpow (Real.log K) (by norm_num : (0 : ℝ) < 3 / 4))
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ (initialWindowOutlierCap A T : ℝ) *
      Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) / T ^ (3 / 4 : ℝ) ∧
      (initialWindowOutlierCap A T : ℝ) * Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) / T ^ (3 / 4 : ℝ) ≤
        A * ((Real.log K + Real.log T) / T ^ (5 / 12 : ℝ)) +
          (Real.log K + Real.log T) / T ^ (3 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hExpOne : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hLogNonneg : 0 ≤ Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) := Real.log_nonneg
      (by linarith only [hExpOne, Nat.cast_nonneg (α := ℝ) ⌈ρ * T / 8⌉₊])
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ ρ * T / 8 by positivity)
    have hOne := mul_le_mul_of_nonneg_left hT (show 0 ≤ Real.exp 1 + 1 by positivity)
    have hArg : Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ) ≤ K * T := by
      dsimp only [K]
      nlinarith only [hCeil, hOne]
    have hLog : Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) ≤ Real.log K + Real.log T := by
      have h := Real.log_le_log (by positivity : 0 < Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) hArg
      rwa [Real.log_mul hK.ne' hTpos.ne'] at h
    have hCount : (initialWindowOutlierCap A T : ℝ) ≤ A * T ^ (1 / 3 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ A * T ^ (1 / 3 : ℝ) by positivity)).le
    have hNumerator := mul_le_mul hCount hLog hLogNonneg (show 0 ≤ A * T ^ (1 / 3 : ℝ) + 1 by positivity)
    refine ⟨by positivity, (div_le_div_of_nonneg_right hNumerator (Real.rpow_nonneg hTpos.le _)).trans_eq ?_⟩
    have hPow : T ^ (3 / 4 : ℝ) = T ^ (1 / 3 : ℝ) * T ^ (5 / 12 : ℝ) := by
      rw [← Real.rpow_add hTpos]
      norm_num
    rw [hPow]
    field_simp
    <;> ring
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hLimit

theorem eventually_initialWindow_filter_admissible {A ρ ε H : ℝ}
    (hA : 0 ≤ A) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, H ≤ (initialWindowJetBaseline T : ℝ) ∧
      (initialWindowOutlierCap A T : ℝ) * Real.log (Real.exp 1 + (⌈ρ * T / 8⌉₊ : ℝ)) ≤
        ε * (initialWindowJetBaseline T : ℝ) := by
  filter_upwards [initialWindowJetBaseline_tendsto.eventually (eventually_ge_atTop H),
    (tendsto_initialWindow_filter_loss hA hρ).eventually (eventually_le_nhds hε),
    eventually_gt_atTop (0 : ℝ)] with T hHeight hLoss hT
  refine ⟨hHeight, ?_⟩
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hT (3 / 4 : ℝ))).mp hLoss
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le)

theorem initialWindowJetBaseline_div_linear_tendsto :
    Tendsto (fun T : ℝ => (initialWindowJetBaseline T : ℝ) / T) atTop (𝓝 0) := by
  simpa only [initialWindowJetBaseline, Real.rpow_one] using
    tendsto_rounded_rpow_div_rpow (by norm_num : (0 : ℝ) < 1) (by norm_num : (3 / 4 : ℝ) < 1)

theorem initialWindow_signed_baseline_sum_sublinear :
    Tendsto (fun T : ℝ => 2 * ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) *
      (initialWindowJetBaseline T : ℝ) / T) atTop (𝓝 0) := by
  have hLog : Tendsto (fun T : ℝ => (3 * Real.log T) / T ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.const_mul 3)
  have hIndex := shallowUpperDyadicIndex_sublinear (fun T : ℝ => T ^ (1 / 4 : ℝ))
    (fun T => 3 * Real.log T) (tendsto_rpow_atTop (by norm_num))
    ((eventually_ge_atTop (1 : ℝ)).mono (fun T hT => mul_nonneg (by norm_num) (Real.log_nonneg hT))) hLog
  have hUpper : Tendsto (fun T : ℝ => 4 * (((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) /
      T ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hIndex.const_mul 4
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ 2 * ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) *
      (initialWindowJetBaseline T : ℝ) / T ∧
      2 * ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) * (initialWindowJetBaseline T : ℝ) / T ≤
        4 * (((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) / T ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hOne : 1 ≤ T ^ (3 / 4 : ℝ) := Real.one_le_rpow hT (by norm_num)
    have hCeil := Nat.ceil_lt_add_one (Real.rpow_nonneg hTpos.le (3 / 4 : ℝ))
    have hBase : (initialWindowJetBaseline T : ℝ) ≤ 2 * T ^ (3 / 4 : ℝ) := by
      dsimp only [initialWindowJetBaseline]
      linarith only [hCeil, hOne]
    have hNumerator := mul_le_mul_of_nonneg_left hBase
      (show 0 ≤ 2 * ((shallowUpperDyadicIndex (3 * Real.log T) + 1 : ℕ) : ℝ) by positivity)
    refine ⟨by positivity, (div_le_div_of_nonneg_right hNumerator hTpos.le).trans_eq ?_⟩
    have hPow : T = T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    conv_lhs => arg 2; rw [hPow]
    field_simp
    <;> ring
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hUpper

end KacFiniteMomentLimitSet
