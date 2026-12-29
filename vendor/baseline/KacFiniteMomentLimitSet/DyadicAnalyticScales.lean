import KacFiniteMomentLimitSet.AnalyticBlockGeometry
import KacFiniteMomentLimitSet.StretchedExponential

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def dyadicLogScale (b : ℕ) : ℝ := Real.log ((2 ^ b : ℕ) : ℝ)

theorem dyadicLogScale_eq (b : ℕ) : dyadicLogScale b = (b : ℝ) * Real.log 2 := by
  unfold dyadicLogScale
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

theorem dyadicLogScale_tendsto : Tendsto dyadicLogScale atTop atTop := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := tendsto_natCast_atTop_atTop.const_mul_atTop hLog
  convert h using 1
  funext b
  rw [dyadicLogScale_eq]
  ring

theorem dyadicLogScale_exp (b : ℕ) : Real.exp (dyadicLogScale b) = ((2 ^ b : ℕ) : ℝ) :=
  Real.exp_log (by positivity)

theorem analyticBlockSize_dyadic (b : ℕ) : analyticBlockSize (dyadicLogScale b) = 2 * 2 ^ b := by
  unfold analyticBlockSize
  rw [dyadicLogScale_exp, show (2 : ℝ) * ((2 ^ b : ℕ) : ℝ) = ((2 * 2 ^ b : ℕ) : ℝ) by push_cast; ring,
    Nat.ceil_natCast]

theorem summable_dyadicLogScale_exp {E : ℝ} (hE : 0 < E) :
    Summable (fun b : ℕ => Real.exp (-E * dyadicLogScale b)) := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := summable_stretched_exponential (by norm_num : (0 : ℝ) < 1) (mul_pos hE hLog)
  convert h using 1
  funext b
  rw [dyadicLogScale_eq, Real.rpow_one]
  congr 1
  ring

end KacFiniteMomentLimitSet
