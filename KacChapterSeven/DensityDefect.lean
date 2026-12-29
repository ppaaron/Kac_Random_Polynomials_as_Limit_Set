import KacChapterSeven.DensityCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def densityNear (i l r : ℕ) : Prop :=
  |(i:ℝ)-l| ≤ densityRadius r

open scoped Classical in
def densityDefect (m : Path) (r₀ n N : ℕ) (w : MarkTable) (i : ℕ) :=
  ∑ l ∈ Finset.range N, if densityNear i l (densityRank m r₀ n w l) then
    (densityRank m r₀ n w l:ℝ) else 0

variable {m : Path} {r₀ n N i l r : ℕ} {w : MarkTable}

theorem densityDefect_nonneg (m : Path) (r₀ n N : ℕ) (w : MarkTable) (i : ℕ) :
    0 ≤ densityDefect m r₀ n N w i := by
  unfold densityDefect
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem densityDefect_total (m : Path) (r₀ n N : ℕ) (w : MarkTable) (G : Finset ℕ) :
    (∑ i ∈ G, densityDefect m r₀ n N w i) ≤
      ∑ l ∈ Finset.range N, densityPrice (densityRank m r₀ n w l) := by
  classical
  unfold densityDefect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l _
  let r := densityRank m r₀ n w l
  let S := G.filter fun i => densityNear i l r
  have ht := separated_count (j:=l) (by decide : 0 < 1) (unit_separated S)
    (Nat.cast_nonneg (α:=ℝ) (densityRadius r))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [Nat.cast_one,div_one] at ht
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)

theorem densityDefect_controls (hl : l < N) (hf : densityDefect m r₀ n N w i < r)
    (hn : |(i:ℝ)-l| ≤ densityRadius r) : densityRank m r₀ n w l < r := by
  classical
  by_contra! h
  have he : densityNear i l (densityRank m r₀ n w l) :=
    hn.trans (Nat.cast_le.mpr (densityRadius_mono h))
  apply hf.not_ge
  unfold densityDefect
  refine le_trans ?_ (Finset.single_le_sum (a:=l) (fun _ _ => ?_) (Finset.mem_range.mpr hl))
  · rw [if_pos he]; exact Nat.cast_le.mpr h
  split_ifs <;> positivity

theorem densityRadius_depth {r : ℕ} (hr : 3 ≤ r) :
    (nearbyDepth r:ℝ) ≤ densityRadius r := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have ht : 1 ≤ Real.log r := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hj := Real.log_le_log (by linarith : (0:ℝ)<r)
    (show (r:ℝ) ≤ r+1 by linarith)
  unfold densityRadius nearbyDepth
  linarith only [ht,hj,Nat.lt_floor_add_one (1000*Real.log ((r:ℝ)+1)),
    Nat.ceil_lt_add_one (show 0 ≤ 100*Real.log r by linarith)]

end KacChapterSeven
