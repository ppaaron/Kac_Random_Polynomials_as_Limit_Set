import Mathlib

set_option autoImplicit false

/-! An explicit p-series tail bound for the sparsity estimate (B.58). -/

open Finset Set Filter MeasureTheory
open scoped BigOperators Topology

namespace KacFiniteMomentLimitSet

theorem finite_power_tail_le {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    (∑ j ∈ range N, ((m : ℝ) + (j : ℝ)) ^ (-(1 + γ))) ≤
      (1 + 1 / γ) * (m : ℝ) ^ (-γ) := by
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmone : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  cases N with
  | zero => simp only [sum_range_zero]; positivity
  | succ N =>
    have hMono : AntitoneOn (fun x : ℝ => x ^ (-(1 + γ)))
        (Icc (m : ℝ) ((m : ℝ) + N)) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (hmpos.trans_le hx.1) hxy (by linarith)
    have hSum := hMono.sum_le_integral
    have hz : (0 : ℝ) ∉ uIcc (m : ℝ) ((m : ℝ) + N) := by
      rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      intro h
      linarith [h.1]
    have hExp : -(1 + γ) + 1 = -γ := by ring
    have hInt : (∫ x in (m : ℝ)..(m : ℝ) + N, x ^ (-(1 + γ))) =
        (((m : ℝ) + N) ^ (-γ) - (m : ℝ) ^ (-γ)) / (-γ) := by
      simpa only [hExp] using integral_rpow
        (a := (m : ℝ)) (b := (m : ℝ) + N) (r := -(1 + γ))
        (Or.inr ⟨by linarith, hz⟩)
    have hIntBound : (∫ x in (m : ℝ)..(m : ℝ) + N, x ^ (-(1 + γ))) ≤
        (m : ℝ) ^ (-γ) / γ := by
      rw [hInt]
      have he : (((m : ℝ) + N) ^ (-γ) - (m : ℝ) ^ (-γ)) / (-γ) =
          ((m : ℝ) ^ (-γ) - ((m : ℝ) + N) ^ (-γ)) / γ := by ring
      rw [he]
      apply div_le_div_of_nonneg_right _ hγ.le
      have h := Real.rpow_nonneg (show 0 ≤ (m : ℝ) + N by positivity) (-γ)
      linarith
    have hPow : (m : ℝ) ^ (-(1 + γ)) ≤ (m : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hmone (by linarith)
    rw [sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    calc
      _ ≤ (m : ℝ) ^ (-(1 + γ)) +
          ∫ x in (m : ℝ)..(m : ℝ) + N, x ^ (-(1 + γ)) := by
        linarith only [hSum]
      _ ≤ (m : ℝ) ^ (-γ) + (m : ℝ) ^ (-γ) / γ := add_le_add hPow hIntBound
      _ = _ := by ring

theorem tsum_power_tail_le {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : 0 < m) :
    (∑' j : ℕ, ((m : ℝ) + (j : ℝ)) ^ (-(1 + γ))) ≤
      (1 + 1 / γ) * (m : ℝ) ^ (-γ) := by
  have hSum : Summable (fun j : ℕ => ((m : ℝ) + (j : ℝ)) ^ (-(1 + γ))) := by
    have h := (summable_nat_add_iff m).mpr (Real.summable_nat_rpow.mpr
      (show -(1 + γ) < -1 by linarith))
    simpa only [Nat.cast_add, add_comm] using h
  exact le_of_tendsto hSum.hasSum.tendsto_sum_nat
    (Eventually.of_forall (finite_power_tail_le hγ hm))

end KacFiniteMomentLimitSet
