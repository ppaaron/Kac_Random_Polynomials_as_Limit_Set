import KacFiniteMomentLimitSet.RightTransitionIndices
import KacFiniteMomentLimitSet.SparseCoreWindow

set_option autoImplicit false

open Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eventually_rightTransition_lower_geometry :
    ∀ᶠ T : ℝ in atTop, 1 ≤ sparseCoreRight T ∧
      4 * Real.exp (-2 * sparseCoreRight T) < 1 / (2 : ℝ) ^ rightTransitionLowerIndex T := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (56 : ℝ), eventually_log_le_eighth_linear,
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).eventually
      (eventually_gt_atTop (4 * Real.exp 12 : ℝ))] with T hT hLogT hSquare
  have hTpos : 0 < T := by linarith only [hT]
  have hNonneg : 0 ≤ (T - 4 * Real.log T) / Real.log 2 :=
    div_nonneg (by linarith only [hT, hLogT]) hLog.le
  have hFloor := Nat.floor_le hNonneg
  have hArg : Real.log 2 * (rightTransitionLowerIndex T : ℝ) ≤ T - 4 * Real.log T := by
    have h := mul_le_mul_of_nonneg_right hFloor hLog.le
    have hEq : ((T - 4 * Real.log T) / Real.log 2) * Real.log 2 = T - 4 * Real.log T := by field_simp
    change (rightTransitionLowerIndex T : ℝ) * Real.log 2 ≤ _ at h
    calc
      _ = (rightTransitionLowerIndex T : ℝ) * Real.log 2 := mul_comm _ _
      _ ≤ _ := h
      _ = _ := hEq
  have hInvPow : Real.exp (-(T - 4 * Real.log T)) ≤ 1 / (2 : ℝ) ^ rightTransitionLowerIndex T := by
    have hEq : 1 / (2 : ℝ) ^ rightTransitionLowerIndex T =
        Real.exp (-(Real.log 2 * (rightTransitionLowerIndex T : ℝ))) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp only [one_div]
    rw [hEq]
    exact Real.exp_le_exp.mpr (neg_le_neg hArg)
  have hInvForm : Real.exp (-(T - 4 * Real.log T)) = T ^ 4 / Real.exp T := by
    rw [show -(T - 4 * Real.log T) = 4 * Real.log T - T by ring, Real.exp_sub,
      show (4 : ℝ) * Real.log T = (4 : ℕ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log hTpos]
  have hCoreForm : Real.exp (-2 * sparseCoreRight T) = Real.exp 12 * T ^ 2 / Real.exp T := by
    dsimp only [sparseCoreRight, gaussianCoreRight]
    rw [show -2 * (T / 2 - Real.log T - 6) = 12 + (Real.log T + Real.log T) - T by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hTpos]
    ring
  refine ⟨?_, ?_⟩
  · dsimp only [sparseCoreRight, gaussianCoreRight]
    linarith only [hT, hLogT]
  · rw [hCoreForm]
    rw [hInvForm] at hInvPow
    apply lt_of_lt_of_le (b := T ^ 4 / Real.exp T) ?_ hInvPow
    have hMul := mul_lt_mul_of_pos_right hSquare (pow_pos hTpos 2)
    rw [← mul_div_assoc]
    apply (div_lt_div_iff_of_pos_right (Real.exp_pos T)).mpr
    nlinarith only [hMul]

theorem eventually_rightTransition_upper_geometry :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) → (n : ℝ) ≤ 2 * Real.exp T →
      1 ≤ gaussianFiniteCoreEndpoint n ∧
      1 / (2 : ℝ) ^ rightTransitionUpperIndex T ≤ Real.exp (-2 * gaussianFiniteCoreEndpoint n) := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (max 2 (8 * (Real.log 2 + 1))),
    eventually_log_le_eighth_linear] with T hT hLogT
  intro n hnLo hnHi
  have hTwo : 2 ≤ T := (le_max_left _ _).trans hT
  have hTpos : 0 < T := by linarith only [hTwo]
  have hNpos : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hnLo
  have hLnLo : T ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos T) hnLo
    rwa [Real.log_exp] at h
  have hLnHi : Real.log (n : ℝ) ≤ T + Real.log 2 := by
    have h := Real.log_le_log hNpos hnHi
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at h
    linarith only [h]
  have hLnPos : 0 < Real.log (n : ℝ) := hTpos.trans_le hLnLo
  have hLnLn : Real.log (Real.log (n : ℝ)) ≤ Real.log T + Real.log 2 := by
    have hLogTwo : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
    have h := Real.log_le_log hLnPos (show Real.log (n : ℝ) ≤ 2 * T by linarith only [hLnHi, hLogTwo, hTwo])
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hTpos.ne'] at h
    linarith only [h]
  have hEnd : 1 ≤ gaussianFiniteCoreEndpoint n := by
    have hLarge := (le_max_right 2 (8 * (Real.log 2 + 1))).trans hT
    dsimp only [gaussianFiniteCoreEndpoint]
    linarith only [hLnLo, hLnLn, hLogT, hLarge, hLog]
  refine ⟨hEnd, ?_⟩
  have hCeil := Nat.le_ceil ((T - 2 * Real.log T + Real.log 2) / Real.log 2)
  have hArg : T - 2 * Real.log T + Real.log 2 ≤ Real.log 2 * (rightTransitionUpperIndex T : ℝ) := by
    have h := (div_le_iff₀ hLog).mp hCeil
    change T - 2 * Real.log T + Real.log 2 ≤ (rightTransitionUpperIndex T : ℝ) * Real.log 2 at h
    linarith only [h]
  have hInvPow : 1 / (2 : ℝ) ^ rightTransitionUpperIndex T ≤
      Real.exp (-(T - 2 * Real.log T + Real.log 2)) := by
    have hEq : 1 / (2 : ℝ) ^ rightTransitionUpperIndex T =
        Real.exp (-(Real.log 2 * (rightTransitionUpperIndex T : ℝ))) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp only [one_div]
    rw [hEq]
    exact Real.exp_le_exp.mpr (neg_le_neg hArg)
  have hInvForm : Real.exp (-(T - 2 * Real.log T + Real.log 2)) = T ^ 2 / (2 * Real.exp T) := by
    rw [show -(T - 2 * Real.log T + Real.log 2) =
      (Real.log T + Real.log T) - (Real.log 2 + T) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hTpos,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hEndForm : Real.exp (-2 * gaussianFiniteCoreEndpoint n) = (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    dsimp only [gaussianFiniteCoreEndpoint]
    rw [show -2 * (Real.log (n : ℝ) / 2 - Real.log (Real.log (n : ℝ))) =
      (Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ))) - Real.log (n : ℝ) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hLnPos, Real.exp_log hNpos, pow_two]
  rw [hEndForm]
  rw [hInvForm] at hInvPow
  exact hInvPow.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hTpos.le hLnLo 2) (by positivity)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hNpos hnHi))

end KacFiniteMomentLimitSet
