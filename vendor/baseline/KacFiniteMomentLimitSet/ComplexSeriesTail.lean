import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem hasSum_nat_succ_geometric {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) (1 / (1 - r) ^ 2) := by
  have hNorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hNorm).add (hasSum_geometric_of_lt_one hr hr₁)
  convert h using 1
  · funext j
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hr₁)]
    ring

theorem complex_series_tail_bound {a : ℕ → ℂ} {n : ℕ} {z : ℂ} {T r : ℝ}
    (hT : 0 ≤ T) (hr : 0 ≤ r) (hr₁ : r < 1) (hz : ‖z‖ ≤ r)
    (hTail : ∀ k : ℕ, ‖a (k + (n + 1))‖ ≤ T * ((k : ℝ) + 1)) :
    Summable (fun j : ℕ => a j * z ^ j) ∧
      ‖(∑' j : ℕ, a j * z ^ j) - (∑ j ∈ range (n + 1), a j * z ^ j)‖ ≤
        T * r ^ (n + 1) / (1 - r) ^ 2 := by
  let F (k : ℕ) := a (k + (n + 1)) * z ^ (k + (n + 1))
  let B (k : ℕ) := (T * r ^ (n + 1)) * (((k : ℝ) + 1) * r ^ k)
  have hB : HasSum B (T * r ^ (n + 1) / (1 - r) ^ 2) := by
    have h := (hasSum_nat_succ_geometric hr hr₁).mul_left (T * r ^ (n + 1))
    convert h using 1 <;> ring
  have hPoint (k : ℕ) : ‖F k‖ ≤ B k := by
    dsimp only [F]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (T * ((k : ℝ) + 1)) * r ^ (k + (n + 1)) := mul_le_mul (hTail k)
        (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = _ := by dsimp only [B]; rw [pow_add]; ring
  have hFNorm : Summable (fun k => ‖F k‖) := hB.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPoint
  have hF : Summable F := hFNorm.of_norm
  have hFull : Summable (fun j : ℕ => a j * z ^ j) := (summable_nat_add_iff (n + 1)).mp hF
  refine ⟨hFull, ?_⟩
  have hEq : (∑' j : ℕ, a j * z ^ j) - (∑ j ∈ range (n + 1), a j * z ^ j) = ∑' k, F k := by
    have h := hFull.sum_add_tsum_nat_add (n + 1)
    rw [← h, add_sub_cancel_left]
  rw [hEq, ← hB.tsum_eq]
  exact (norm_tsum_le_tsum_norm hFNorm).trans (hFNorm.tsum_le_tsum hPoint hB.summable)

end KacFiniteMomentLimitSet
