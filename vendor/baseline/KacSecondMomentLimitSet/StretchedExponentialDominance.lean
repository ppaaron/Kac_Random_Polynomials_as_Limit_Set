import Mathlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem tendsto_linear_mul_exp_neg_rpow {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    Tendsto (fun L : ℝ => L*Real.exp (-c*L^κ)) atTop (𝓝 0) := by
  have hBase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/κ) c hc
  have hLimit := hBase.comp (tendsto_rpow_atTop hκ)
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  dsimp only [Function.comp_def]
  rw [←Real.rpow_mul hL,mul_one_div_cancel hκ.ne',Real.rpow_one]

theorem eventually_linear_le_exp_rpow {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, A*L ≤ Real.exp (c*L^κ) := by
  have hLimit := (tendsto_linear_mul_exp_neg_rpow hκ hc).const_mul A
  filter_upwards [hLimit.eventually (eventually_le_nhds (by simp : A*0 < (1 : ℝ)))] with L hL
  have h := mul_le_mul_of_nonneg_right hL (Real.exp_pos (c*L^κ)).le
  have hExp : Real.exp (-c*L^κ)*Real.exp (c*L^κ) = 1 := by
    rw [←Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hEq : A*(L*Real.exp (-c*L^κ))*Real.exp (c*L^κ) = A*L := by
    calc
      _ = A*L*(Real.exp (-c*L^κ)*Real.exp (c*L^κ)) := by ring
      _ = _ := by rw [hExp,mul_one]
  rwa [hEq,one_mul] at h

end KacSecondMomentLimitSet
