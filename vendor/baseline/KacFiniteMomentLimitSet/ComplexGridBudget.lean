import KacFiniteMomentLimitSet.FiniteComplexGrid
import KacFiniteMomentLimitSet.PowerScaleErrors

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem rectangle_grid_card_le {a b h δ : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (hδ : 0 < δ) :
    (((⌈(b - a) / δ⌉₊ + 1) * (⌈(2 * h) / δ⌉₊ + 1) : ℕ) : ℝ) ≤
      ((b - a) / δ + 2) * (2 * h / δ + 2) := by
  push_cast
  apply mul_le_mul
  · have h := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hδ.le)
    linarith only [h]
  · have h : (⌈(2 * h) / δ⌉₊ : ℝ) < (2 * h) / δ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ (2 : ℝ) * h by positivity) hδ.le)
    linarith only [h]
  · positivity
  · exact add_nonneg (div_nonneg (sub_nonneg.mpr hab) hδ.le) (by norm_num)

theorem eventually_rectangle_grid_exponential_budget :
    ∀ᶠ T : ℝ in atTop, ∀ a b h : ℝ, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ h → h ≤ 1 / 4 →
      (((⌈(b - a) / Real.exp (-10 * T)⌉₊ + 1) *
        (⌈(2 * h) / Real.exp (-10 * T)⌉₊ + 1) : ℕ) : ℝ) ≤ Real.exp (21 * T) := by
  have hGrowth := (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop (9 : ℝ))
  filter_upwards [hGrowth, eventually_ge_atTop (1 : ℝ)] with T hGrowth hT
  intro a b h ha hab hb hh hh₁
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hInv : 1 / Real.exp (-10 * T) = Real.exp (10 * T) := by
    rw [show -10 * T = -(10 * T) by ring, Real.exp_neg]
    simp
  have hExp₁ : 1 ≤ Real.exp (10 * T) := Real.one_le_exp (by positivity)
  have hOne : 1 ≤ T * Real.exp (10 * T) :=
    by simpa only [one_mul] using mul_le_mul hT hExp₁ (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hT)
  have hWidth : (b - a) / Real.exp (-10 * T) + 2 ≤ 3 * T * Real.exp (10 * T) := by
    rw [div_eq_mul_one_div, hInv]
    have hW := mul_le_mul_of_nonneg_right (show b - a ≤ T by linarith only [ha, hb]) (Real.exp_pos (10 * T)).le
    nlinarith only [hW, hOne]
  have hHeight : 2 * h / Real.exp (-10 * T) + 2 ≤ 3 * T * Real.exp (10 * T) := by
    rw [div_eq_mul_one_div, hInv]
    have hH := mul_le_mul_of_nonneg_right (show 2 * h ≤ T by linarith only [hh₁, hT]) (Real.exp_pos (10 * T)).le
    nlinarith only [hH, hOne]
  have hPoly : 9 * T ^ 2 ≤ Real.exp T := (le_div_iff₀ (sq_pos_of_pos hT₀)).mp hGrowth
  apply (rectangle_grid_card_le hab hh (Real.exp_pos _)).trans
  calc
    _ ≤ (3 * T * Real.exp (10 * T)) * (3 * T * Real.exp (10 * T)) :=
      mul_le_mul hWidth hHeight (by positivity) (by positivity)
    _ = (9 * T ^ 2) * Real.exp (20 * T) := by
      rw [show 20 * T = 10 * T + 10 * T by ring, Real.exp_add]
      ring
    _ ≤ Real.exp T * Real.exp (20 * T) := mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventually_polynomial_exponential_stretched {κ c : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hc : 0 < c) (M E D : ℝ) :
    ∀ᶠ T : ℝ in atTop, M * T ^ E * Real.exp (-c * T) ≤ Real.exp (-D * T ^ κ) := by
  have hUniform := eventually_uniform_power_scale_error hκ hκ₁ hc (E + 1) D
  filter_upwards [hUniform, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop M] with T hUniform hT hM
  have hSaving := hUniform (Real.exp T) (Real.exp_pos T) (by simp)
  have hExp : Real.exp T ^ (-c) = Real.exp (-c * T) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos T), Real.log_exp]
    congr 1
    ring
  rw [hExp, Real.rpow_add (zero_lt_one.trans_le hT), Real.rpow_one] at hSaving
  have h := mul_le_mul_of_nonneg_right hM
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) E) (Real.exp_pos (-c * T)).le)
  apply le_trans _ hSaving
  nlinarith only [h]

theorem eventually_stretched_exp_linear_lower {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, M * T ≤ Real.exp (L * T ^ κ) := by
  let C := max M 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right M 1)
  have hRatio : Tendsto (fun T : ℝ => Real.log C / T ^ κ + Real.log T / T ^ κ) atTop (𝓝 0) := by
    simpa only [add_zero] using ((tendsto_rpow_atTop hκ).const_div_atTop (Real.log C)).add
      (isLittleO_log_rpow_atTop hκ).tendsto_div_nhds_zero
  filter_upwards [hRatio.eventually (eventually_le_nhds hL), eventually_ge_atTop (1 : ℝ)] with T hRatio hT
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hBound : Real.log C + Real.log T ≤ L * T ^ κ := by
    have h := mul_le_mul_of_nonneg_right hRatio (Real.rpow_pos_of_pos hT₀ κ).le
    have hEq : (Real.log C / T ^ κ + Real.log T / T ^ κ) * T ^ κ = Real.log C + Real.log T := by
      field_simp [(Real.rpow_pos_of_pos hT₀ κ).ne']
    rwa [hEq] at h
  calc
    _ ≤ C * T := mul_le_mul_of_nonneg_right (le_max_left M 1) hT₀.le
    _ = Real.exp (Real.log C + Real.log T) := by rw [Real.exp_add, Real.exp_log hC, Real.exp_log hT₀]
    _ ≤ _ := Real.exp_le_exp.mpr hBound

theorem eventually_double_exponential_budget {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (C A D : ℝ) :
    ∀ᶠ T : ℝ in atTop, C * Real.exp (A * T) * Real.exp (-Real.exp (L * T ^ κ)) ≤ Real.exp (-D * T) := by
  have hGrowth := eventually_stretched_exp_linear_lower hκ hL (A + D + 1)
  have hConst := Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)
  filter_upwards [hGrowth, hConst] with T hGrowth hConst
  calc
    _ ≤ Real.exp T * Real.exp (A * T) * Real.exp (-Real.exp (L * T ^ κ)) := by gcongr
    _ = Real.exp (T + A * T - Real.exp (L * T ^ κ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hGrowth])

theorem eventually_complex_grid_lipschitz_accuracy {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (M E D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, L ≤ M * T ^ E * Real.exp (3 * T) →
      2 * L * Real.exp (-10 * T) ≤ Real.exp (-D * T ^ κ) / 2 := by
  filter_upwards [eventually_polynomial_exponential_stretched hκ hκ₁ (by norm_num : (0 : ℝ) < 7)
    (4 * M) E D] with T hSmall
  intro L hL
  calc
    _ ≤ 2 * (M * T ^ E * Real.exp (3 * T)) * Real.exp (-10 * T) := by gcongr
    _ = ((4 * M) * T ^ E * Real.exp (-7 * T)) / 2 := by
      rw [show -7 * T = 3 * T + -10 * T by ring, Real.exp_add]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hSmall (by norm_num)

theorem residual_derivative_exponential_budget {m n : ℕ} {T : ℝ}
    (hm : (m : ℝ) ≤ 4 * Real.exp T) (hn : (n : ℝ) + 1 ≤ 4 * Real.exp T) :
    40 * ((m : ℝ) + n) * ((n : ℝ) + 1) ^ 2 ≤ 5120 * Real.exp (3 * T) := by
  have hMN : (m : ℝ) + n ≤ 8 * Real.exp T := by linarith only [hm, hn]
  calc
    _ ≤ 40 * (8 * Real.exp T) * (4 * Real.exp T) ^ 2 := by gcongr
    _ = _ := by rw [show 3 * T = (3 : ℕ) * T by norm_num, Real.exp_nat_mul]; ring

theorem gaussian_derivative_exponential_budget {N : ℕ} {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hN : (N : ℝ) + 1 ≤ 4 * Real.exp T) :
    10 * (C * T * ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ 2 ≤ (640 * C) * T * Real.exp (3 * T) := by
  calc
    _ ≤ 10 * (C * T * (4 * Real.exp T)) * (4 * Real.exp T) ^ 2 := by gcongr
    _ = _ := by rw [show 3 * T = (3 : ℕ) * T by norm_num, Real.exp_nat_mul]; ring

end KacFiniteMomentLimitSet
