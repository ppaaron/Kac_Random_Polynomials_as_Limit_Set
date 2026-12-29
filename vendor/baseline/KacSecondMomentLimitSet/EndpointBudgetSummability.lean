import KacSecondMomentLimitSet.EndpointSelectedParameters
import KacFiniteMomentLimitSet.StretchedExponential

set_option autoImplicit false

open KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem summable_endpoint_budget : Summable endpointSummableBudget := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < endpointDecayRate * (Real.log 2) ^ (3 / 4 : ℝ) :=
    mul_pos endpointDecayRate_pos (Real.rpow_pos_of_pos hLog _)
  have hStretch := summable_stretched_exponential (by norm_num : (0 : ℝ) < 3 / 4) hc
  have hDyadic : Summable (fun b : ℕ => Real.exp (-(endpointDecayRate * (dyadicLogScale b) ^ (3 / 4 : ℝ)))) := by
    convert hStretch using 1
    ext b
    rw [dyadicLogScale_eq, Real.mul_rpow (Nat.cast_nonneg _) hLog.le]
    congr 1
    ring
  have hExp : Summable (fun b : ℕ => Real.exp (-(2 * dyadicLogScale b))) := by
    simpa only [neg_mul] using summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 2)
  exact (hDyadic.mul_left (1024 * Real.exp 1 ^ 2)).add hExp

end KacSecondMomentLimitSet
