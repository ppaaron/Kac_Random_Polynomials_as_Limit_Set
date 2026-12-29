import KacFiniteMomentLimitSet.DyadicLocalFilters
import KacFiniteMomentLimitSet.AdmissibleRevealedRemainder

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem microcell_filter_log_coordinate (i : ℕ) (r : Bool × ℕ) {c h : ℝ}
    (hc : 0 < c) (hh : 0 < h) :
    Real.log ((c / (2 : ℝ) ^ r.2) * ((i : ℝ) + 1) / h) =
      (Real.log ((i : ℝ) + 1) + Real.log c) - (r.2 : ℝ) * Real.log 2 - Real.log h := by
  have hEq : (c / (2 : ℝ) ^ r.2) * ((i : ℝ) + 1) / h =
      c * (((i : ℝ) + 1) / ((2 : ℝ) ^ r.2 * h)) := by ring
  rw [hEq, Real.log_mul hc.ne' (by positivity), dyadic_filter_log_coordinate i r hh]
  ring

set_option maxHeartbeats 1400000 in
theorem microcell_high_filter_total_cost
    (J : Finset ℕ) (ℓ : ℕ → ℝ) (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ)
    {c H : ℝ} (hc : 0 < c) (hH : 2 ≤ H) (hℓ : ∀ i ∈ J, 0 ≤ ℓ i) (hMin : ∀ r ∈ F, H ≤ h r) :
    (∑ r ∈ F, ((localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r)).card : ℝ) *
      Real.log (Real.exp 1 + h r)) ≤
        localFilterCostConstant (1 / 8) * Real.log (Real.exp 1 + H) / H * ∑ i ∈ J, ℓ i := by
  classical
  have hEq (r : Bool × ℕ) (hr : r ∈ F) : localHighKernelFilter J ℓ (c / (2 : ℝ) ^ r.2) (h r) =
      J.filter (fun i : ℕ => (1 / 8 : ℝ) * h r *
        (1 + |(Real.log ((i : ℝ) + 1) + Real.log c) - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i) := by
    apply Finset.filter_congr
    intro i _
    rw [microcell_filter_log_coordinate i r hc (by linarith only [hH, hMin r hr]),
      show h r / 8 = (1 / 8 : ℝ) * h r by ring]
  calc
    _ = ∑ r ∈ F, ((J.filter (fun i : ℕ => (1 / 8 : ℝ) * h r *
          (1 + |(Real.log ((i : ℝ) + 1) + Real.log c) - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i)).card : ℝ) *
        Real.log (Real.exp 1 + h r) := Finset.sum_congr rfl (fun r hr => by rw [hEq r hr])
    _ ≤ _ := total_local_filter_cost J ℓ (fun i => Real.log ((i : ℝ) + 1) + Real.log c) F h
      (by norm_num : (0 : ℝ) < 1 / 8) hH hℓ hMin

end KacFiniteMomentLimitSet
