import KacFiniteMomentLimitSet.CappedMeanBudget

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem outlierCost_nonnegative {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (x : ℝ) :
    0 ≤ outlierCost a τ x := by
  unfold outlierCost
  split_ifs with hx
  · exact add_nonneg ha (Real.log_nonneg ((one_le_div hτ).mpr hx.le))
  · rfl

theorem abs_le_threshold_mul_exp_outlierCost {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (x : ℝ) :
    |x| ≤ τ * Real.exp (outlierCost a τ x) := by
  by_cases hx : τ < |x|
  · have hRatio : 0 < |x| / τ := div_pos (hτ.trans hx) hτ
    rw [outlierCost, if_pos hx, Real.exp_add, Real.exp_log hRatio]
    have hExp : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha
    calc
      _ ≤ Real.exp a * |x| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (abs_nonneg x)
      _ = _ := by field_simp
  · rw [outlierCost, if_neg hx, Real.exp_zero, mul_one]
    exact le_of_not_gt hx

theorem logarithmicOutlierCost_nonnegative {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ) :
    0 ≤ logarithmicOutlierCost L i x :=
  outlierCost_nonnegative (by
    have h := Real.log_nonneg (show 1 ≤ (i : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) i])
    linarith only [h]) (outlierThreshold_pos hL i) x

theorem logarithmicOutlierCost_amplitude {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ) :
    |x| ≤ L * Real.sqrt ((i : ℝ) + 1) * Real.exp (logarithmicOutlierCost L i x) := by
  have h := abs_le_threshold_mul_exp_outlierCost (a := 1 + Real.log ((i : ℝ) + 1))
    (by
      have h := Real.log_nonneg (show 1 ≤ (i : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) i])
      linarith only [h]) (outlierThreshold_pos hL i) x
  simpa only [logarithmicOutlierCost, outlierThreshold_eq_sqrt] using h

theorem logarithmicOutlierCost_ge_weight {L : ℝ} (hL : 0 < L) (i : ℕ) (x : ℝ)
    (hx : outlierThreshold L i < |x|) :
    1 + Real.log ((i : ℝ) + 1) ≤ logarithmicOutlierCost L i x := by
  rw [logarithmicOutlierCost, outlierCost, if_pos hx]
  have hLog : 0 ≤ Real.log (|x| / outlierThreshold L i) :=
    Real.log_nonneg ((one_le_div (outlierThreshold_pos hL i)).mpr hx.le)
  linarith only [hLog]

theorem finite_outlier_weight_sum_le_budget {L : ℝ} (hL : 0 < L) (ξ : ℕ → ℝ)
    (J D : Finset ℕ) (hJD : J ⊆ D) (hJ : ∀ i ∈ J, outlierThreshold L i < |ξ i|) :
    (∑ i ∈ J, (1 + Real.log ((i : ℝ) + 1))) ≤ ∑ i ∈ D, logarithmicOutlierCost L i (ξ i) := by
  calc
    _ ≤ ∑ i ∈ J, logarithmicOutlierCost L i (ξ i) :=
      Finset.sum_le_sum (fun i hi => logarithmicOutlierCost_ge_weight hL i (ξ i) (hJ i hi))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hJD (fun i _ _ => logarithmicOutlierCost_nonnegative hL i (ξ i))

end KacFiniteMomentLimitSet
