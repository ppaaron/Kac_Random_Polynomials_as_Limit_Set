import KacChapterSeven.DensityTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def densityRadius (r : ℕ) := ⌊1000*Real.log ((r:ℝ)+1)⌋₊

def densityPrice (r : ℕ) := (2*(densityRadius r:ℝ)+1)*r

theorem densityRadius_mono : Monotone densityRadius := by
  intro r s h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by gcongr)) (by norm_num))

theorem densityPrice_nonneg (r : ℕ) : 0 ≤ densityPrice r := by
  unfold densityPrice
  positivity

theorem densityPrice_mono : Monotone densityPrice := by
  intro r s h
  unfold densityPrice
  have := densityRadius_mono h
  gcongr

theorem densityPrice_small : ∀ᶠ r : ℕ in atTop,
    densityRate r * Real.exp (384*densityPrice r) ≤ 0.000001 * (2*Real.exp (-(r:ℝ))) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<0.00000001)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 10000] with r hh hr
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at hh
  have hr' : (10000:ℝ) ≤ r := by exact_mod_cast hr
  have hu : Real.log ((r:ℝ)+1) ≤ 2*Real.log r := by
    have hx := Real.log_le_log (by positivity) (show (r:ℝ)+1 ≤ r^2 by nlinarith)
    rwa [Real.log_pow,Nat.cast_ofNat] at hx
  have hl := Real.log_nonneg (show (1:ℝ) ≤ r+1 by simp)
  have hd : (densityRadius r:ℝ) ≤ 0.00002*r := by
    unfold densityRadius
    linarith [Nat.floor_le (show 0 ≤ 1000*Real.log ((r:ℝ)+1) by positivity)]
  have he : -(r:ℝ)^2/2 + 384*densityPrice r ≤ -r - 32 := by
    unfold densityPrice
    nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) r)]
  have h₁ : (2000000:ℝ) ≤ Real.exp 32 := by
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ Real.exp 1) 32
    rw [←Real.exp_nat_mul] at hv
    norm_num at hv
    linarith
  rw [densityRate,mul_assoc,←Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Real.exp_sub,←mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-(r:ℝ))).le]

end KacChapterSeven
