import KacFiniteMomentLimitSet.HighExponentSectionBound
import KacFiniteMomentLimitSet.SparseAnalyticRows
import KacFiniteMomentLimitSet.GaussianCoreTailScales

set_option autoImplicit false

open Finset Filter
open scoped BigOperators Topology

namespace KacFiniteMomentLimitSet

theorem fullReversedComplexSection_sub (X Y : ℕ → ℝ) (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullReversedComplexSection X n σ z - fullReversedComplexSection Y n σ z =
      complexNormalizedSection (fun j => σ ^ j * (X (n - j) - Y (n - j))) n z := by
  simp only [fullReversedComplexSection, complexNormalizedSection, mul_sub,
    Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

set_option maxHeartbeats 1600000 in
theorem prefix_restoration_complex_bound
    (X Y : ℕ → ℝ) {n m : ℕ} {T σ : ℝ}
    (hT : 0 < T) (hσ : |σ| = 1) (hn : 2 * m ≤ n)
    (hm : Real.exp T ≤ 2 * (m : ℝ)) (hN : (n : ℝ) + 1 ≤ 4 * Real.exp T)
    (hAgree : ∀ i ≤ n, m ≤ i → X i = Y i)
    (hX : ∀ i ≤ n, |X i| ≤ Real.exp (2 * T))
    (hY : ∀ i ≤ n, |Y i| ≤ Real.exp (2 * T))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) (hz : z.re ≤ gaussianCoreRight T) :
    ‖fullReversedComplexSection X n σ z - fullReversedComplexSection Y n σ z‖ ≤
      16 * Real.exp (3 * T - T ^ 2 / 8) := by
  let a (j : ℕ) := σ ^ j * (X (n - j) - Y (n - j))
  have hZero : ∀ j < m, a j = 0 := by
    intro j hj
    dsimp only [a]
    rw [hAgree (n - j) (Nat.sub_le _ _) (by omega), sub_self, mul_zero]
  have hBound : ∀ j ≤ n, |a j| ≤ 2 * Real.exp (2 * T) := by
    intro j _hj
    dsimp only [a]
    rw [abs_mul, abs_pow, hσ, one_pow, one_mul]
    exact (abs_sub _ _).trans (by linarith only [hX (n - j) (Nat.sub_le _ _), hY (n - j) (Nat.sub_le _ _)])
  have hBase := high_exponent_complex_section_bound a (m := m) (by positivity) hZero hBound hx hy hz
  have hRate : Real.exp (-(m : ℝ) * Real.exp (-2 * gaussianCoreRight T) / 4) ≤ Real.exp (-T ^ 2 / 8) := by
    have hMul := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-2 * gaussianCoreRight T)).le
    rw [gaussianCoreRight_effective_length hT] at hMul
    exact Real.exp_le_exp.mpr (by nlinarith only [hMul])
  rw [fullReversedComplexSection_sub]
  refine hBase.trans ?_
  calc
    _ ≤ 2 * (4 * Real.exp T) * (2 * Real.exp (2 * T)) * Real.exp (-T ^ 2 / 8) := by
      gcongr
    _ = _ := by
      rw [show 16 * Real.exp (3 * T - T ^ 2 / 8) =
        16 * (Real.exp T * Real.exp (2 * T) * Real.exp (-T ^ 2 / 8)) by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring]
      ring

theorem eventually_prefix_restoration_tolerance {κ : ℝ} (hκ : κ < 1) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, 16 * Real.exp (3 * T - T ^ 2 / 8) ≤ Real.exp (-D * T ^ κ) := by
  filter_upwards [eventually_ge_atTop (max 1 (Real.log 16)),
    eventually_ge_atTop (8 * (max D 0 + 4))] with T hT hLarge
  have hOne : 1 ≤ T := (le_max_left _ _).trans hT
  have hLog : Real.log 16 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := zero_lt_one.trans_le hOne
  have hSixteen : (16 : ℝ) ≤ Real.exp T := by
    have h := Real.exp_le_exp.mpr hLog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 16)] at h
  have hPower : T ^ κ ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hOne hκ.le
  have hD : D * T ^ κ ≤ max D 0 * T :=
    (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.rpow_nonneg hTpos.le _)).trans
      (mul_le_mul_of_nonneg_left hPower (le_max_right D 0))
  calc
    _ ≤ Real.exp T * Real.exp (3 * T - T ^ 2 / 8) :=
      mul_le_mul_of_nonneg_right hSixteen (Real.exp_pos _).le
    _ = Real.exp (4 * T - T ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hLarge hTpos.le
      nlinarith only [h, hD]

end KacFiniteMomentLimitSet
