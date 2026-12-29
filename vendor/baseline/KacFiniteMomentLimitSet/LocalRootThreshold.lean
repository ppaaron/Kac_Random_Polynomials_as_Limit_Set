import KacFiniteMomentLimitSet.CountPowerExponential

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def localRootThreshold (T : ℝ) : ℕ := ⌈T ^ (3 / 4 : ℝ)⌉₊

theorem localRootThreshold_bounds {T : ℝ} (hT : 1 ≤ T) :
    T ^ (3 / 4 : ℝ) ≤ (localRootThreshold T : ℝ) ∧
      (localRootThreshold T : ℝ) ≤ 2 * T ^ (3 / 4 : ℝ) := by
  have hPow : 1 ≤ T ^ (3 / 4 : ℝ) := Real.one_le_rpow hT (by norm_num)
  refine ⟨Nat.le_ceil _, ?_⟩
  have hCeil := Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hT) (3 / 4 : ℝ))
  change (localRootThreshold T : ℝ) < T ^ (3 / 4 : ℝ) + 1 at hCeil
  linarith only [hCeil, hPow]

theorem tendsto_localRootThreshold_atTop : Tendsto localRootThreshold atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually (eventually_ge_atTop (n : ℝ))]
    with T hT
  exact Nat.cast_le.mp (hT.trans (Nat.le_ceil _))

theorem eventually_localRootThreshold_error {κ c₀ c : ℝ}
    (hκ : 3 / 4 < κ) (hc₀ : 0 < c₀) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, c * (localRootThreshold T : ℝ) ≤ c₀ * T ^ κ := by
  have hGrowth := (tendsto_rpow_atTop (sub_pos.mpr hκ)).eventually (eventually_ge_atTop (2 * c / c₀))
  filter_upwards [hGrowth, eventually_ge_atTop (1 : ℝ)] with T hGrowth hT
  have hFactor := (div_le_iff₀ hc₀).mp hGrowth
  have h := mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg (zero_le_one.trans hT) (3 / 4 : ℝ))
  have hPower : T ^ (κ - 3 / 4) * T ^ (3 / 4 : ℝ) = T ^ κ := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hT), sub_add_cancel]
  have hBound := mul_le_mul_of_nonneg_left (localRootThreshold_bounds hT).2 hc.le
  have hCompare : 2 * c * T ^ (3 / 4 : ℝ) ≤ c₀ * T ^ κ := by
    calc
      _ ≤ (T ^ (κ - 3 / 4) * c₀) * T ^ (3 / 4 : ℝ) := h
      _ = c₀ * (T ^ (κ - 3 / 4) * T ^ (3 / 4 : ℝ)) := by ring
      _ = _ := by rw [hPower]
  nlinarith only [hCompare, hBound]

theorem eventually_localRootThreshold_union_budget {d B G : ℝ}
    (hd : 0 < d) (hB : 0 < B) (hG : 0 < G) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      (N : ℝ) * (B * Real.exp (-d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ)))) ≤
        Real.exp (-D * T) := by
  have hGrowth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
    (eventually_ge_atTop ((|D| + 2) / d))
  have hExp := eventually_stretched_exp_linear_lower (κ := 1) (L := 1) (by norm_num) (by norm_num) (2 * G * B)
  simp only [Real.rpow_one, one_mul] at hExp
  filter_upwards [hGrowth, hExp, eventually_ge_atTop (1 : ℝ)] with T hGrowth hExp hT
  intro N hN
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  have hH := (localRootThreshold_bounds hT).1
  have hSqrt : T ^ (3 / 8 : ℝ) ≤ Real.sqrt (localRootThreshold T : ℝ) := by
    have h := Real.sqrt_le_sqrt hH
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le] at h
    norm_num at h
    exact h
  have hProduct : T * T ^ (1 / 8 : ℝ) ≤
      (localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ) := by
    have h := mul_le_mul hH hSqrt (Real.rpow_nonneg hTPos.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_add hTPos] at h
    have hPower : T * T ^ (1 / 8 : ℝ) = T ^ ((3 / 4 : ℝ) + (3 / 8 : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hTPos]
      congr 1
      norm_num
    rwa [← hPower] at h
  have hCoefficient := (div_le_iff₀ hd).mp hGrowth
  have hCost : (|D| + 2) * T ≤ d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hCoefficient hTPos.le
    have h' := mul_le_mul_of_nonneg_left hProduct hd.le
    nlinarith only [h, h']
  have hPrefactor : (N : ℝ) * B ≤ Real.exp T := by
    have hScale := mul_le_mul_of_nonneg_left (by linarith only [hT] : 1 + T ≤ 2 * T) hG.le
    have h := mul_le_mul_of_nonneg_right (hN.trans hScale) hB.le
    exact h.trans (by nlinarith only [hExp])
  calc
    _ = ((N : ℝ) * B) * Real.exp (-d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ))) := by ring
    _ ≤ Real.exp T * Real.exp (-d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ))) :=
      mul_le_mul_of_nonneg_right hPrefactor (Real.exp_pos _).le
    _ = Real.exp (T - d * ((localRootThreshold T : ℝ) * Real.sqrt (localRootThreshold T : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hCost, hTPos, mul_le_mul_of_nonneg_right (le_abs_self D) hTPos.le])

end KacFiniteMomentLimitSet
