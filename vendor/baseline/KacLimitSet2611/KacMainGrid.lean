import KacLimitSet2611.KacBadCellProbabilityRate

/-! The derivative bound dictates the sampling resolution. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianMainGridSize (B κ : ℝ) (n : ℕ) : ℕ :=
  ⌈B*Real.log ((n:ℝ)+1)/kacMainTolerance κ n⌉₊

theorem gaussianMainGrid_mesh {B κ : ℝ} (n : ℕ) :
    B*Real.log ((n:ℝ)+1)/((gaussianMainGridSize B κ n:ℝ)+1) ≤ kacMainTolerance κ n := by
  have hd := kacMainTolerance_pos κ n
  have hc : B*Real.log ((n:ℝ)+1)/kacMainTolerance κ n ≤ (gaussianMainGridSize B κ n:ℝ) :=
    Nat.le_ceil _
  have h := (div_le_iff₀ hd).mp hc
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [h,hd]

theorem gaussianMainGrid_size_le {B κ : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : 2 ≤ n)
    (hL : 1 ≤ Real.log (n:ℝ)) (hδ : kacMainTolerance κ n ≤ 1) :
    (gaussianMainGridSize B κ n:ℝ)+2 ≤
      (2*B+3)*Real.log (n:ℝ)/kacMainTolerance κ n := by
  let δ := kacMainTolerance κ n
  let T := Real.log (n:ℝ)
  let N := (n:ℝ)+1
  let m := gaussianMainGridSize B κ n
  have hd : 0 < δ := kacMainTolerance_pos κ n
  have hv : 0 ≤ B*Real.log N/δ := by
    apply div_nonneg (mul_nonneg hB (Real.log_nonneg _)) hd.le
    unfold N
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hc := Nat.ceil_lt_add_one hv
  change (m:ℝ) < B*Real.log N/δ+1 at hc
  have hl := mul_le_mul_of_nonneg_left (log_degree_succ_le_two_log hn) hB
  change B*Real.log N ≤ B*(2*T) at hl
  have hc' := (lt_div_iff₀' hd).mp (show (m:ℝ)-1 < B*Real.log N/δ by linarith only [hc])
  change (m:ℝ)+2 ≤ (2*B+3)*T/δ
  apply (le_div_iff₀ hd).mpr
  change δ ≤ 1 at hδ
  change 1 ≤ T at hL
  nlinarith only [hc',hl,hδ,hL]

end KacLimitSet2611
