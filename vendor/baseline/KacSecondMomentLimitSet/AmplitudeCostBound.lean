import KacSecondMomentLimitSet.InverseSquareRootSum
import KacFiniteMomentLimitSet.OutlierBudget

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def amplitudeThreshold (L : ℝ) (i : ℕ) : ℝ :=
  L * Real.sqrt ((i : ℝ) + 1)

noncomputable def amplitudeCost (L : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  KacFiniteMomentLimitSet.outlierCost 1 (amplitudeThreshold L i) x

theorem amplitudeThreshold_pos {L : ℝ} (hL : 0 < L) (i : ℕ) :
    0 < amplitudeThreshold L i :=
  mul_pos hL (Real.sqrt_pos.mpr (by positivity))

theorem measurable_amplitudeCost (L : ℝ) (i : ℕ) : Measurable (amplitudeCost L i) :=
  KacFiniteMomentLimitSet.measurable_outlierCost _ _

theorem sum_amplitude_exponential_excess_le {L : ℝ} (hL : 0 < L) (n : ℕ) (x : ℝ) :
    (∑ i ∈ range n, (Real.exp (amplitudeCost L i x) - 1)) ≤
      (2 * Real.exp 1 / L ^ 2) * x ^ 2 := by
  classical
  let u := |x| / L
  let N := ⌊u ^ 2⌋₊
  let S := (range n).filter (fun i => amplitudeThreshold L i < |x|)
  have hu : 0 ≤ u := div_nonneg (abs_nonneg x) hL.le
  have hSubset : S ⊆ range N := by
    intro i hi
    have hx := (Finset.mem_filter.mp hi).2
    have hs : Real.sqrt ((i : ℝ) + 1) < u := by
      apply (lt_div_iff₀ hL).mpr
      simpa only [amplitudeThreshold, mul_comm] using hx
    have hSq := Real.sq_sqrt (show 0 ≤ (i : ℝ) + 1 by positivity)
    have hiU : ((i + 1 : ℕ) : ℝ) ≤ u ^ 2 := by push_cast; nlinarith only [hs, hSq, hu, Real.sqrt_nonneg ((i : ℝ) + 1)]
    have hiN : i + 1 ≤ N := Nat.le_floor hiU
    exact Finset.mem_range.mpr (by omega)
  have hNSqrt : Real.sqrt (N : ℝ) ≤ u := by
    calc
      _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (Nat.floor_le (sq_nonneg u))
      _ = _ := Real.sqrt_sq hu
  have hTerm (i : ℕ) (hx : amplitudeThreshold L i < |x|) :
      Real.exp (amplitudeCost L i x) - 1 ≤
        (Real.exp 1 * u) * (1 / Real.sqrt ((i : ℝ) + 1)) := by
    have hT := amplitudeThreshold_pos hL i
    have hS : Real.sqrt ((i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hE : Real.exp (amplitudeCost L i x) =
        (Real.exp 1 * u) * (1 / Real.sqrt ((i : ℝ) + 1)) := by
      dsimp only [amplitudeCost]
      rw [KacFiniteMomentLimitSet.outlierCost, if_pos hx, Real.exp_add,
        Real.exp_log (div_pos (hT.trans hx) hT)]
      dsimp only [amplitudeThreshold, u]
      field_simp
    rw [hE]
    linarith
  have hFirst : (∑ i ∈ range n, (Real.exp (amplitudeCost L i x) - 1)) ≤
      ∑ i ∈ S, (Real.exp 1 * u) * (1 / Real.sqrt ((i : ℝ) + 1)) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _hi
    by_cases hx : amplitudeThreshold L i < |x|
    · simp only [if_pos hx]
      exact hTerm i hx
    · simp only [if_neg hx]
      simp only [amplitudeCost, KacFiniteMomentLimitSet.outlierCost, if_neg hx,
        Real.exp_zero, sub_self, le_refl]
  have hSecond : (∑ i ∈ S, (Real.exp 1 * u) * (1 / Real.sqrt ((i : ℝ) + 1))) ≤
      ∑ i ∈ range N, (Real.exp 1 * u) * (1 / Real.sqrt ((i : ℝ) + 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
    intro i _hi _hnot
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hu)
      (div_nonneg zero_le_one (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ i ∈ range N, (Real.exp 1 * u) * (1 / Real.sqrt ((i : ℝ) + 1)) := hFirst.trans hSecond
    _ = (Real.exp 1 * u) * ∑ i ∈ range N, 1 / Real.sqrt ((i : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.exp 1 * u) * (2 * Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inverse_square_root_le N) (mul_nonneg (Real.exp_pos _).le hu)
    _ ≤ (Real.exp 1 * u) * (2 * u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNSqrt (by norm_num))
        (mul_nonneg (Real.exp_pos _).le hu)
    _ = 2 * Real.exp 1 * u ^ 2 := by ring
    _ = _ := by dsimp only [u]; rw [div_pow, sq_abs]; ring

end KacSecondMomentLimitSet
