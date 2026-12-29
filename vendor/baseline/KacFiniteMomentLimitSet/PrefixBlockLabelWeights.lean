import KacFiniteMomentLimitSet.BlockLabelWeightSum

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def prefixBlockLabelCost (h : ℝ) (u : ℕ) {d N : ℕ} : Option (Fin d × Fin N) → ℝ
  | none => h
  | some v => h + 1 + |(v.2.val : ℝ) - (u : ℝ)|

theorem eventually_prefix_block_label_weight_sum {A Λ : ℝ} (hΛ : 0 < Λ) (hGap : Λ < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (h : ℝ) (d N u : ℕ), H ≤ h → (d : ℝ) ≤ h →
      (∑ v : Option (Fin d × Fin N), Real.exp (-(A * prefixBlockLabelCost h u v))) ≤
        Real.exp (-(Λ * h)) := by
  let M := (A + Λ) / 2
  have hΛM : Λ < M := by dsimp only [M]; linarith only [hGap]
  have hMA : M < A := by dsimp only [M]; linarith only [hGap]
  obtain ⟨H, hH, hBlock⟩ := eventually_block_label_weight_sum (hΛ.trans hGap) hMA
  let H₀ := max H (Real.log 2 / (M - Λ))
  refine ⟨H₀, hH.trans (le_max_left _ _), ?_⟩
  intro h d N u hLarge hD
  have hLargeH : H ≤ h := (le_max_left _ _).trans hLarge
  have hh : 0 ≤ h := le_trans (by norm_num) (hH.trans hLargeH)
  have hLog : Real.log 2 ≤ (M - Λ) * h := by
    have hDiv := (le_max_right H (Real.log 2 / (M - Λ))).trans hLarge
    exact (div_le_iff₀ (sub_pos.mpr hΛM)).mp hDiv |>.trans_eq (by ring)
  have hTwo : (2 : ℝ) ≤ Real.exp ((M - Λ) * h) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hLog
  have hFirst : Real.exp (-(A * h)) ≤ Real.exp (-(M * h)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hMA.le hh))
  rw [Fintype.sum_option]
  change Real.exp (-(A * h)) + (∑ v : Fin d × Fin N,
    Real.exp (-(A * (h + 1 + |(v.2.val : ℝ) - (u : ℝ)|)))) ≤ _
  calc
    _ ≤ 2 * Real.exp (-(M * h)) := by linarith only [hFirst, hBlock h d N u hLargeH hD]
    _ ≤ Real.exp ((M - Λ) * h) * Real.exp (-(M * h)) :=
      mul_le_mul_of_nonneg_right hTwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
