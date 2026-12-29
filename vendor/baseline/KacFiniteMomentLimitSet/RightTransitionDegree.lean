import KacFiniteMomentLimitSet.RightTransitionIndices

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_rightTransitionUpper_power :
    ∀ᶠ T : ℝ in atTop, (2 : ℝ) ^ rightTransitionUpperIndex T ≤ 4 * Real.exp T / T ^ 2 := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_log_le_eighth_linear] with T hT hLogT
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hNonneg : 0 ≤ (T - 2 * Real.log T + Real.log 2) / Real.log 2 := by
    apply div_nonneg _ hLog.le
    linarith only [hT, hLogT, hLog]
  have hCeil := Nat.ceil_lt_add_one hNonneg
  have hMult := mul_le_mul_of_nonneg_right hCeil.le hLog.le
  have hExpArg : Real.log 2 * (rightTransitionUpperIndex T : ℝ) ≤ T - 2 * Real.log T + 2 * Real.log 2 := by
    dsimp only [rightTransitionUpperIndex]
    have hEq : ((T - 2 * Real.log T + Real.log 2) / Real.log 2 + 1) * Real.log 2 =
        T - 2 * Real.log T + 2 * Real.log 2 := by field_simp; ring
    change (rightTransitionUpperIndex T : ℝ) * Real.log 2 ≤ _ at hMult
    calc
      _ = (rightTransitionUpperIndex T : ℝ) * Real.log 2 := mul_comm _ _
      _ ≤ _ := hMult
      _ = _ := hEq
  have hPow : (2 : ℝ) ^ rightTransitionUpperIndex T =
      Real.exp (Real.log 2 * (rightTransitionUpperIndex T : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hPow]
  refine (Real.exp_le_exp.mpr hExpArg).trans_eq ?_
  rw [show T - 2 * Real.log T + 2 * Real.log 2 =
    T + (Real.log 2 + Real.log 2) - (Real.log T + Real.log T) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hTpos]
  ring

theorem eventually_rightTransition_degree_cut {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      ∀ s ∈ rightTransitionRows T,
        ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 := by
  filter_upwards [eventually_rightTransitionUpper_power, eventually_ge_atTop (max 1 (8 * ρ + 64))]
    with T hPow hT
  intro n hn s hs
  have hTone : 1 ≤ T := (le_max_left _ _).trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le hTone
  have hLarge : 8 * ρ + 64 ≤ T := (le_max_right _ _).trans hT
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ ρ * T / 8 by positivity)
  have hRate : 64 * (⌈ρ * T / 8⌉₊ : ℝ) ≤ T ^ 2 := by
    have hMul := mul_le_mul_of_nonneg_right hLarge hTpos.le
    nlinarith only [hCeil, hMul, hTone]
  have hPowS : (2 : ℝ) ^ s.2 ≤ 4 * Real.exp T / T ^ 2 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (rightTransitionRows_index_bounds hs).2).trans hPow
  have hProduct : 16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ) ≤ Real.exp T := by
    calc
      _ ≤ 16 * (4 * Real.exp T / T ^ 2) * (⌈ρ * T / 8⌉₊ : ℝ) := by gcongr
      _ = Real.exp T * ((64 * (⌈ρ * T / 8⌉₊ : ℝ)) / T ^ 2) := by ring
      _ ≤ Real.exp T * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (pow_pos hTpos 2)).mpr hRate) (Real.exp_pos _).le
      _ = _ := mul_one _
  apply Nat.ceil_le.mpr
  have hN : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact hProduct.trans (hn.trans hN)

end KacFiniteMomentLimitSet
