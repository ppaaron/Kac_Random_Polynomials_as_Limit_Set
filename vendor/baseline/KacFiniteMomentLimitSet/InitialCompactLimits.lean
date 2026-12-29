import KacFiniteMomentLimitSet.InitialWindowBudgets
import KacFiniteMomentLimitSet.CompactBudgetAsymptotic

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def initialWindowAnchorCap (C T : ℝ) : ℕ := ⌈C * T⌉₊
noncomputable def initialWindowSmallCap (a T : ℝ) : ℕ := ⌊a * T⌋₊

theorem initialWindowOutlierCap_div_rpow_tendsto {A β : ℝ}
    (hA : 0 ≤ A) (hβ : 0 < β) (hGap : (1 / 3 : ℝ) < β) :
    Tendsto (fun T : ℝ => (initialWindowOutlierCap A T : ℝ) / T ^ β) atTop (𝓝 0) := by
  have hLimit : Tendsto (fun T : ℝ => A * (T ^ (1 / 3 : ℝ) / T ^ β) + 1 / T ^ β) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using ((tendsto_rpow_ratio_zero hGap).const_mul A).add
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hβ) : Tendsto (fun T : ℝ => (1 : ℝ) / T ^ β) atTop (𝓝 0))
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ (initialWindowOutlierCap A T : ℝ) / T ^ β ∧
      (initialWindowOutlierCap A T : ℝ) / T ^ β ≤ A * (T ^ (1 / 3 : ℝ) / T ^ β) + 1 / T ^ β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine ⟨by positivity, ?_⟩
    have h := div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ A * T ^ (1 / 3 : ℝ) by positivity)).le (Real.rpow_nonneg hT.le β)
    dsimp only [initialWindowOutlierCap]
    exact h.trans_eq (by ring)
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hLimit

theorem initialWindowOutlierCap_div_linear_tendsto {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun T : ℝ => (initialWindowOutlierCap A T : ℝ) / T) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using initialWindowOutlierCap_div_rpow_tendsto hA
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 / 3 : ℝ) < 1)

theorem initialWindowCut_log_div_tendsto {L₀ : ℝ} (hL₀ : 0 < L₀) :
    Tendsto (fun T : ℝ => Real.log (initialWindowCut L₀ T) / T) atTop (𝓝 0) := by
  have hConst : Tendsto (fun T : ℝ => Real.log L₀ / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hPower : Tendsto (fun T : ℝ => T ^ (2 / 3 : ℝ) / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_ratio_zero (by norm_num : (2 / 3 : ℝ) < 1)
  simpa only [initialWindowCut, Real.log_mul hL₀.ne' (Real.exp_ne_zero _), Real.log_exp, add_div, zero_add]
    using hConst.add hPower

theorem initialWindowSmallCap_div_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ => (initialWindowSmallCap a T : ℝ) / T) atTop (𝓝 a) := by
  have hInv : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hLow : Tendsto (fun T : ℝ => a - 1 / T) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hInv
  have hBounds : ∀ᶠ T : ℝ in atTop, a - 1 / T ≤ (initialWindowSmallCap a T : ℝ) / T ∧
      (initialWindowSmallCap a T : ℝ) / T ≤ a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hFloor := Nat.floor_le (mul_nonneg ha hT.le)
    have hAdd := Nat.lt_floor_add_one (a * T)
    dsimp only [initialWindowSmallCap]
    refine ⟨?_, (div_le_iff₀ hT).mpr hFloor⟩
    apply (le_div_iff₀ hT).mpr
    have hEq : (a - 1 / T) * T = a * T - 1 := by field_simp
    rw [hEq]
    linarith only [hAdd]
  exact hLow.squeeze' tendsto_const_nhds (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2))

theorem initialWindow_prefix_log_div_tendsto {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Tendsto (fun T : ℝ => Real.log ((initialWindowOutlierCap A T : ℝ) +
      (initialWindowAnchorCap C T : ℝ) + 1) / T) atTop (𝓝 0) := by
  have hK : 0 < C + 3 := by linarith only [hC]
  have hLimit : Tendsto (fun T : ℝ => (Real.log (C + 3) + Real.log T) / T) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_const_add_div_rpow (Real.log (C + 3)) (by norm_num : (0 : ℝ) < 1)
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ Real.log ((initialWindowOutlierCap A T : ℝ) +
      (initialWindowAnchorCap C T : ℝ) + 1) / T ∧
      Real.log ((initialWindowOutlierCap A T : ℝ) + (initialWindowAnchorCap C T : ℝ) + 1) / T ≤
        (Real.log (C + 3) + Real.log T) / T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (initialWindowOutlierCap_div_linear_tendsto hA).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
      with T hT hOut
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hOut' : (initialWindowOutlierCap A T : ℝ) ≤ T := by simpa only [one_mul] using (div_le_iff₀ hTpos).mp hOut
    have hAnchor := Nat.ceil_lt_add_one (mul_nonneg hC hTpos.le)
    have hArg : (initialWindowOutlierCap A T : ℝ) + (initialWindowAnchorCap C T : ℝ) + 1 ≤ (C + 3) * T := by
      dsimp only [initialWindowAnchorCap]
      nlinarith only [hOut', hAnchor, hT]
    refine ⟨div_nonneg (Real.log_nonneg (by have h₁ := Nat.cast_nonneg (α := ℝ) (initialWindowOutlierCap A T); have h₂ := Nat.cast_nonneg (α := ℝ) (initialWindowAnchorCap C T); linarith only [h₁, h₂])) hTpos.le, ?_⟩
    have hLog := Real.log_le_log (by positivity : 0 < (initialWindowOutlierCap A T : ℝ) + (initialWindowAnchorCap C T : ℝ) + 1) hArg
    rw [Real.log_mul hK.ne' hTpos.ne'] at hLog
    exact div_le_div_of_nonneg_right hLog hTpos.le
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hLimit

theorem initialWindow_outlier_entropy_sublinear {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun T : ℝ => (((initialWindowOutlierCap A T : ℝ) + 1) *
      Real.log ((initialWindowOutlierCap A T : ℝ) + 2)) / T) atTop (𝓝 0) := by
  have hSmall : Tendsto (fun T : ℝ => ((initialWindowOutlierCap A T : ℝ) + 2) / T) atTop (𝓝 0) := by
    have hConst : Tendsto (fun T : ℝ => (2 : ℝ) / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_div, zero_add] using (initialWindowOutlierCap_div_linear_tendsto hA).add hConst
  have hLimit := tendsto_initialWindow_filter_loss (show 0 ≤ A + 2 by linarith only [hA]) (by norm_num : (0 : ℝ) < 1)
  have hBounds : ∀ᶠ T : ℝ in atTop, 0 ≤ (((initialWindowOutlierCap A T : ℝ) + 1) *
      Real.log ((initialWindowOutlierCap A T : ℝ) + 2)) / T ∧
      (((initialWindowOutlierCap A T : ℝ) + 1) * Real.log ((initialWindowOutlierCap A T : ℝ) + 2)) / T ≤
      (initialWindowOutlierCap (A + 2) T : ℝ) * Real.log (Real.exp 1 + (⌈(1 : ℝ) * T / 8⌉₊ : ℝ)) / T ^ (3 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hSmall.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with T hT hSmall
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hIndex : (initialWindowOutlierCap A T : ℝ) + 2 ≤ (⌈(1 : ℝ) * T / 8⌉₊ : ℝ) := by
      have h := (div_le_iff₀ hTpos).mp hSmall
      have hCeil := Nat.le_ceil ((1 : ℝ) * T / 8)
      linarith only [h, hCeil]
    have hPowOne : 1 ≤ T ^ (1 / 3 : ℝ) := Real.one_le_rpow hT (by norm_num)
    have hCeil := Nat.ceil_lt_add_one (show 0 ≤ A * T ^ (1 / 3 : ℝ) by positivity)
    have hCeil' := Nat.le_ceil ((A + 2) * T ^ (1 / 3 : ℝ))
    have hK : (initialWindowOutlierCap A T : ℝ) + 1 ≤ (initialWindowOutlierCap (A + 2) T : ℝ) := by
      dsimp only [initialWindowOutlierCap]
      nlinarith only [hPowOne, hCeil, hCeil']
    have hLog : Real.log ((initialWindowOutlierCap A T : ℝ) + 2) ≤
        Real.log (Real.exp 1 + (⌈(1 : ℝ) * T / 8⌉₊ : ℝ)) :=
      Real.log_le_log (by positivity) (by have h := Real.exp_pos (1 : ℝ); linarith only [h, hIndex])
    have hLogNonneg : 0 ≤ Real.log ((initialWindowOutlierCap A T : ℝ) + 2) := Real.log_nonneg
      (by have h := Nat.cast_nonneg (α := ℝ) (initialWindowOutlierCap A T); linarith only [h])
    have hNum := mul_le_mul hK hLog hLogNonneg (Nat.cast_nonneg _)
    have hPower : T ^ (3 / 4 : ℝ) ≤ T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (3 / 4 : ℝ) ≤ 1)
    refine ⟨by positivity, (div_le_div_of_nonneg_right hNum hTpos.le).trans ?_⟩
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hLogNonneg.trans hLog))
      (Real.rpow_pos_of_pos hTpos _) hPower
  exact squeeze_zero' (hBounds.mono (fun _ h => h.1)) (hBounds.mono (fun _ h => h.2)) hLimit

theorem initial_compact_budget_limit {L₀ A C a b c r : ℝ}
    (hL₀ : 0 < L₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun T : ℝ => compactDeletedRootBudget (initialWindowCut L₀ T) b c r
      (initialWindowOutlierCap A T) (initialWindowAnchorCap C T) (initialWindowSmallCap a T) / T) atTop
      (𝓝 (a * (1 + (-Real.log (1 - Real.exp (-c))) / (-Real.log (r / Real.exp (-2 * c)))))) := by
  apply compactDeletedRootBudget_div_tendsto (fun T : ℝ => T) (initialWindowCut L₀)
    (initialWindowOutlierCap A) (initialWindowAnchorCap C) (initialWindowSmallCap a) tendsto_id
    (Filter.Eventually.of_forall (fun _ => mul_pos hL₀ (Real.exp_pos _)))
    (initialWindowCut_log_div_tendsto hL₀) (initialWindowOutlierCap_div_linear_tendsto hA)
    (initialWindow_outlier_entropy_sublinear hA) (initialWindow_prefix_log_div_tendsto hA hC) hb
    (initialWindowSmallCap_div_tendsto ha)

end KacFiniteMomentLimitSet
