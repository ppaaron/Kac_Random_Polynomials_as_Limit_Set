import KacSecondMomentLimitSet.EndpointExplicitBlockBudget
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem endpoint_block_upper_budget_of_numeric_bounds {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (b S d h : ℕ)
    (hScale : Real.exp (dyadicLogScale b / 2) ≤ ((2 ^ (b - S) : ℕ) : ℝ))
    (hPrefix : (S : ℝ) * Real.log 2 ≤ endpointDecayRate * (h : ℝ))
    (hRadius : endpointDecayRate * (h : ℝ) ≤ dyadicLogScale b / 4)
    (hDimension : 2 * endpointDimensionFactor r p d ≤ Real.exp ((endpointDecayRate / 2) * (h : ℝ)))
    (hProduct : 4 * dyadicLogScale b ≤ (endpointDecayRate / 2) * (h : ℝ) * (d : ℝ))
    (hCount : 4 * ((S : ℝ) + 1) * Real.exp (1 / 2) ≤ Real.exp (dyadicLogScale b)) :
    endpointBlockUpperBudget r p b S d h ≤
      1024 * Real.exp 1 ^ 2 * Real.exp (-(endpointDecayRate * (h : ℝ))) + Real.exp (-(2 * dyadicLogScale b)) := by
  let T := dyadicLogScale b
  let m := ((2 ^ (b - S) : ℕ) : ℝ)
  let F := endpointDimensionFactor r p d
  let rate := endpointDecayRate * (h : ℝ)
  have hGap : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hF : 0 ≤ F := by unfold F endpointDimensionFactor; positivity
  have hm : 0 < m := by dsimp only [m]; positivity
  have hExpRoot : Real.exp (T / 4) ≤ Real.sqrt m := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hm.le, ← Real.exp_nat_mul]
    convert hScale using 1 <;> dsimp only [T, m] <;> congr 1 <;> norm_num <;> ring
  have hInvRoot : 1 / Real.sqrt m ≤ Real.exp (-rate) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (T / 4)) hExpRoot
    simp only [one_div] at hh
    rw [← Real.exp_neg] at hh
    have hRate : Real.exp (-(T / 4)) ≤ Real.exp (-rate) :=
      Real.exp_le_exp.mpr (neg_le_neg hRadius)
    simpa only [one_div] using hh.trans hRate
  have hBase : F * (1 / Real.sqrt m + Real.exp (-rate)) ≤ Real.exp (-(endpointDecayRate / 2) * (h : ℝ)) := by
    calc
      _ ≤ (2 * F) * Real.exp (-rate) := by
        have hh := mul_le_mul_of_nonneg_left hInvRoot hF
        nlinarith only [hh]
      _ ≤ Real.exp ((endpointDecayRate / 2) * (h : ℝ)) * Real.exp (-rate) :=
        mul_le_mul_of_nonneg_right hDimension (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [rate]; ring
  have hPower : (F * (1 / Real.sqrt m + Real.exp (-rate))) ^ d ≤ Real.exp (-(4 * T)) := by
    calc
      _ ≤ Real.exp (-(endpointDecayRate / 2) * (h : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hBase d
      _ = Real.exp (-((endpointDecayRate / 2) * (h : ℝ) * (d : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [T]; linarith only [hProduct])
  have hPowB : (2 : ℝ) ^ b = Real.exp T := by
    rw [dyadicLogScale_exp, Nat.cast_pow, Nat.cast_ofNat]
  have hRoots : 4 * (2 : ℝ) ^ b * ((S : ℝ) + 1) * Real.exp (1 / 2) *
      (F * (1 / Real.sqrt m + Real.exp (-rate))) ^ d ≤ Real.exp (-(2 * T)) := by
    calc
      _ = Real.exp T * (4 * ((S : ℝ) + 1) * Real.exp (1 / 2)) *
          (F * (1 / Real.sqrt m + Real.exp (-rate))) ^ d := by rw [hPowB]; ring
      _ ≤ Real.exp T * Real.exp T * Real.exp (-(4 * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCount (Real.exp_pos _).le) hPower (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hPowS : (2 : ℝ) ^ S = Real.exp ((S : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hPrefixBound : 1024 * Real.exp 1 ^ 2 * (2 : ℝ) ^ S * Real.exp (-(2 * endpointDecayRate * (h : ℝ))) ≤
      1024 * Real.exp 1 ^ 2 * Real.exp (-rate) := by
    calc
      _ = (1024 * Real.exp 1 ^ 2) * Real.exp ((S : ℝ) * Real.log 2 - 2 * endpointDecayRate * (h : ℝ)) := by
        rw [hPowS, mul_assoc, ← Real.exp_add]
        congr 1
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [rate]; linarith only [hPrefix])) (by positivity)
  exact add_le_add hPrefixBound hRoots

end KacSecondMomentLimitSet
