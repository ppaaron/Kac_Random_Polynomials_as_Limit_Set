import KacFiniteMomentLimitSet.LocalFilterCharging

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def dyadicLocalFilterSet (J : Finset ℕ) (ℓ : ℕ → ℝ)
    (h : Bool × ℕ → ℝ) (a : ℝ) (r : Bool × ℕ) : Finset ℕ := by
  classical
  exact J.filter (fun i : ℕ => a * h r * (1 + |Real.log (((i : ℝ) + 1) / ((2 : ℝ) ^ r.2 * h r))|) ≤ ℓ i)

theorem dyadic_filter_log_coordinate (i : ℕ) (r : Bool × ℕ) {h : ℝ} (hh : 0 < h) :
    Real.log (((i : ℝ) + 1) / ((2 : ℝ) ^ r.2 * h)) =
      Real.log ((i : ℝ) + 1) - (r.2 : ℝ) * Real.log 2 - Real.log h := by
  rw [Real.log_div (by positivity) (mul_pos (pow_pos (by norm_num) _) hh).ne',
    Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hh.ne', Real.log_pow]
  ring

set_option maxHeartbeats 1000000 in
theorem dyadic_local_filter_total_cost
    (J : Finset ℕ) (ℓ : ℕ → ℝ) (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ)
    {a H : ℝ} (ha : 0 < a) (hH : 2 ≤ H) (hℓ : ∀ i ∈ J, 0 ≤ ℓ i) (hMin : ∀ r ∈ F, H ≤ h r) :
    (∑ r ∈ F, ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r)) ≤
      localFilterCostConstant a * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
  have hEq (r : Bool × ℕ) (hr : r ∈ F) : dyadicLocalFilterSet J ℓ h a r =
      J.filter (fun i : ℕ => a * h r * (1 + |Real.log ((i : ℝ) + 1) - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i) := by
    classical
    apply Finset.filter_congr
    intro i _
    rw [dyadic_filter_log_coordinate i r (by linarith only [hH, hMin r hr])]
  calc
    _ = ∑ r ∈ F, ((J.filter (fun i : ℕ =>
        a * h r * (1 + |Real.log ((i : ℝ) + 1) - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i)).card : ℝ) *
          Real.log (Real.exp 1 + h r) := Finset.sum_congr rfl (fun r hr => by rw [hEq r hr])
    _ ≤ _ := total_local_filter_cost J ℓ (fun i => Real.log ((i : ℝ) + 1)) F h ha hH hℓ hMin

theorem inadmissible_dyadic_filter_threshold_sum
    (J : Finset ℕ) (ℓ : ℕ → ℝ) (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ)
    {a H ε₀ : ℝ} (ha : 0 < a) (hH : 2 ≤ H) (hε₀ : 0 < ε₀)
    (hℓ : ∀ i ∈ J, 0 ≤ ℓ i) (hMin : ∀ r ∈ F, H ≤ h r) :
    (∑ r ∈ F.filter (fun r => ε₀ * h r <
      ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r)), h r) ≤
      (localFilterCostConstant a / ε₀) * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
  classical
  let B := F.filter (fun r => ε₀ * h r <
    ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r))
  have hNonneg (r : Bool × ℕ) (hr : r ∈ F) :
      0 ≤ ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact Real.log_nonneg (by linarith only [hMin r hr, hH, Real.exp_pos (1 : ℝ)])
  have hCost : ε₀ * (∑ r ∈ B, h r) ≤
      localFilterCostConstant a * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
    calc
      _ = ∑ r ∈ B, ε₀ * h r := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ B, ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r) :=
        Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2.le)
      _ ≤ ∑ r ∈ F, ((dyadicLocalFilterSet J ℓ h a r).card : ℝ) * Real.log (Real.exp 1 + h r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r hr _ => hNonneg r hr)
      _ ≤ _ := dyadic_local_filter_total_cost J ℓ F h ha hH hℓ hMin
  have hCost' : (∑ r ∈ B, h r) * ε₀ ≤
      localFilterCostConstant a * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
    simpa only [mul_comm ε₀] using hCost
  have hDivide := (le_div_iff₀ hε₀).mpr hCost'
  calc
    _ ≤ (localFilterCostConstant a * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i)) / ε₀ := hDivide
    _ = _ := by ring

end KacFiniteMomentLimitSet
