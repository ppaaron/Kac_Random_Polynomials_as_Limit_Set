import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem logarithm_width_linear_bound {q x w : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    Real.log (1 + x + w) ≤ Real.log q + (1 + w) / q + x / q := by
  have ht : 0 < 1 + x + w := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos ht hq)
  rw [Real.log_div ht.ne' hq.ne'] at hh
  have hSplit : (1 + x + w) / q = (1 + w) / q + x / q := by ring
  rw [hSplit] at hh
  have hNonneg : (0 : ℝ) ≤ 1 := by norm_num
  linarith only [hh, hNonneg]

noncomputable def shallowCompressionWidth (ω w : ℝ) : ℝ := 32 + (1 / 2) * Real.log (1 + ω + w)

noncomputable def deepCompressionWidth (q : ℕ) (C ω w : ℝ) : ℝ :=
  max 1 ((ω + w + Real.log C) / (2 * (q : ℝ) + 2))

theorem compression_widths_linear_bound {q : ℕ} (hq : 1 ≤ q) {C ω w : ℝ}
    (hC : 1 ≤ C) (hω : 0 ≤ ω) (hw : 0 ≤ w) :
    shallowCompressionWidth ω w + deepCompressionWidth q C ω w ≤
      (33 + (1 / 2) * (Real.log (q : ℝ) + (1 + w) / q) +
        (w + Real.log C) / (2 * (q : ℝ) + 2)) + ω / q := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hDen : 0 < 2 * (q : ℝ) + 2 := by positivity
  have hLog := Real.log_nonneg hC
  have hShallow := logarithm_width_linear_bound hqpos hω hw
  have hNum : 0 ≤ (ω + w + Real.log C) / (2 * (q : ℝ) + 2) := by positivity
  have hDeep : deepCompressionWidth q C ω w ≤ 1 + (ω + w + Real.log C) / (2 * (q : ℝ) + 2) := by
    apply max_le
    · linarith only [hNum]
    · linarith
  have hRatio : ω / (2 * (q : ℝ) + 2) ≤ ω / (2 * (q : ℝ)) :=
    div_le_div_of_nonneg_left hω (by positivity) (by linarith)
  unfold shallowCompressionWidth
  have hId : ω / (2 * (q : ℝ)) + (1 / 2) * (ω / q) = ω / q := by
    field_simp [ne_of_gt hqpos] <;> ring
  have hSplit : (ω + w + Real.log C) / (2 * (q : ℝ) + 2) =
      ω / (2 * (q : ℝ) + 2) + (w + Real.log C) / (2 * (q : ℝ) + 2) := by ring
  rw [hSplit] at hDeep
  nlinarith only [hDeep, hShallow, hRatio, hId]

theorem finite_compression_width_budget {ι : Type*} (S : Finset ι) (ω : ι → ℝ)
    {q : ℕ} (hq : 1 ≤ q) {C w ρ : ℝ} (hC : 1 ≤ C) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hω : ∀ i ∈ S, 0 ≤ ω i) :
    (∑ i ∈ S, (shallowCompressionWidth (ω i) w + deepCompressionWidth q C (ω i) w + 4 * ρ)) ≤
      ((33 + (1 / 2) * (Real.log (q : ℝ) + (1 + w) / q) +
        (w + Real.log C) / (2 * (q : ℝ) + 2)) + 4 * ρ) * S.card + (∑ i ∈ S, ω i) / q := by
  calc
    _ ≤ ∑ i ∈ S, (((33 + (1 / 2) * (Real.log (q : ℝ) + (1 + w) / q) +
        (w + Real.log C) / (2 * (q : ℝ) + 2)) + (ω i) / q) + 4 * ρ) :=
      sum_le_sum (fun i hi => add_le_add (compression_widths_linear_bound hq hC (hω i hi) hw) (le_refl (4 * ρ)))
    _ = _ := by simp [sum_add_distrib, sum_const, sum_div]; ring

end KacSecondMomentLimitSet
