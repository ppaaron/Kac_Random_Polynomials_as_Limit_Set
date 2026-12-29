import KacFiniteMomentLimitSet.ShallowTanhGeometry

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def initialWindowCut (L₀ T : ℝ) : ℝ := L₀ * Real.exp (T ^ (2 / 3 : ℝ))
noncomputable def initialWindowOutlierCap (A T : ℝ) : ℕ := ⌈A * T ^ (1 / 3 : ℝ)⌉₊
noncomputable def initialWindowJetBaseline (T : ℝ) : ℕ := ⌈T ^ (3 / 4 : ℝ)⌉₊

theorem tendsto_rpow_ratio_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun T : ℝ => T ^ a / T ^ b) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [← Real.rpow_sub hT]
  congr 1
  ring

theorem tendsto_log_const_add_div_rpow (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => (C + Real.log T) / T ^ a) atTop (𝓝 0) := by
  have hConst : Tendsto (fun T : ℝ => C / T ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha)
  have hLog := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  simpa only [add_div, zero_add] using hConst.add hLog

theorem initialWindowCut_lower {L₀ T : ℝ} (hL₀ : 0 ≤ L₀) (hT : 0 ≤ T) : L₀ ≤ initialWindowCut L₀ T := by
  have h := Real.one_le_exp (Real.rpow_nonneg hT (2 / 3 : ℝ))
  simpa only [mul_one, initialWindowCut] using mul_le_mul_of_nonneg_left h hL₀

theorem initialWindowOutlierCap_log_cut_lower {L₀ A T : ℝ}
    (hL₀ : 1 ≤ L₀) (hA : 0 ≤ A) (hT : 0 < T) :
    A * T ≤ (initialWindowOutlierCap A T : ℝ) * Real.log (initialWindowCut L₀ T) := by
  have hL₀pos : 0 < L₀ := zero_lt_one.trans_le hL₀
  have hLog : T ^ (2 / 3 : ℝ) ≤ Real.log (initialWindowCut L₀ T) := by
    rw [initialWindowCut, Real.log_mul hL₀pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith only [Real.log_nonneg hL₀]
  have hCeil : A * T ^ (1 / 3 : ℝ) ≤ (initialWindowOutlierCap A T : ℝ) := Nat.le_ceil _
  have h := mul_le_mul hCeil hLog (Real.rpow_nonneg hT.le (2 / 3 : ℝ)) (Nat.cast_nonneg _)
  have hEq : (A * T ^ (1 / 3 : ℝ)) * T ^ (2 / 3 : ℝ) = A * T := by
    rw [mul_assoc, ← Real.rpow_add hT, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  rwa [hEq] at h

theorem initialWindowJetBaseline_tendsto :
    Tendsto (fun T : ℝ => (initialWindowJetBaseline T : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun T => Nat.le_ceil (T ^ (3 / 4 : ℝ)))
  exact tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)

theorem eventually_initialWindowCut_cap_bound {L₀ : ℝ} (hL₀ : 1 ≤ L₀) :
    ∀ᶠ T : ℝ in atTop,
      4 * initialWindowCut L₀ T + 4 ≤ Real.exp ((1 / 64 : ℝ) * (initialWindowJetBaseline T : ℝ)) := by
  let K := 4 * L₀ + 4
  have hK : 0 < K := by dsimp only [K]; linarith only [hL₀]
  have hRatio : Tendsto (fun T : ℝ =>
      Real.log K / T ^ (3 / 4 : ℝ) + T ^ (2 / 3 : ℝ) / T ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have hConst : Tendsto (fun T : ℝ => Real.log K / T ^ (3 / 4 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    simpa only [zero_add] using hConst.add (tendsto_rpow_ratio_zero (by norm_num : (2 / 3 : ℝ) < 3 / 4))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hRatio.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with T hT hSmall
  have hPow : 0 < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  have hBudget : Real.log K + T ^ (2 / 3 : ℝ) ≤ (1 / 64 : ℝ) * T ^ (3 / 4 : ℝ) := by
    rw [← add_div] at hSmall
    exact (div_le_iff₀ hPow).mp hSmall
  have hExp : 1 ≤ Real.exp (T ^ (2 / 3 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hT.le _)
  calc
    _ ≤ K * Real.exp (T ^ (2 / 3 : ℝ)) := by dsimp only [initialWindowCut, K]; nlinarith only [hExp]
    _ = Real.exp (Real.log K + T ^ (2 / 3 : ℝ)) := by rw [Real.exp_add, Real.exp_log hK]
    _ ≤ Real.exp ((1 / 64 : ℝ) * T ^ (3 / 4 : ℝ)) := Real.exp_le_exp.mpr hBudget
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))

end KacFiniteMomentLimitSet
