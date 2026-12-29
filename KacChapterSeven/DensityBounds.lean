import KacChapterSeven.DensityDefect

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m : Path} {r₀ n N i l r : ℕ} {w : MarkTable}

theorem near_density_bound (hm : ∀ i, 2 ≤ m i) (hr₀ : 3 ≤ r₀) (hr : r₀ ≤ r)
    (hl : l < N) (hf : densityDefect m r₀ n N w i < r)
    (hn : |(i:ℝ)-l| ≤ nearbyDepth r) {u : ℝ} (hu : 0 ≤ u) :
    ((occupied (initialSites m n l u) w).card:ℝ) ≤ 2*(r:ℝ)^2*(1+u) :=
  densityRank_good hm (by omega) hr
    (densityDefect_controls hl hf (hn.trans (densityRadius_depth (hr₀.trans hr)))) hu

theorem far_density_bound (hm : ∀ i, 2 ≤ m i) (hr₀ : 3 ≤ r₀) (hr : r₀ ≤ r)
    (hl : l < N) (hf : densityDefect m r₀ n N w i < r)
    {κ : ℝ} (hk : (nearbyDepth r:ℝ) ≤ κ) (hd : |(i:ℝ)-l| ≤ 3*κ)
    {u : ℝ} (hu : 0 ≤ u) :
    ((occupied (initialSites m n l u) w).card:ℝ) ≤ Real.exp κ*(1+u) := by
  let z := densityRank m r₀ n w l
  let q := max r (z+1)
  have hq : z < q := Nat.lt_of_succ_le (le_max_right _ _)
  have hq' : r₀ ≤ q := hr.trans (le_max_left _ _)
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr₀.trans hr
  have ht : 1 ≤ Real.log r := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hh := (Nat.le_ceil (100*Real.log r)).trans hk
  have hs : 1+2*Real.log q ≤ κ := by
    by_cases he : z < r
    · rw [show q = r from max_eq_left he]
      linarith
    have hj : (densityRadius z:ℝ) < |(i:ℝ)-l| := by
      apply lt_of_not_ge
      intro hg
      apply hf.not_ge
      unfold densityDefect
      refine le_trans ?_ (Finset.single_le_sum (a:=l) (fun _ _ => ?_) (Finset.mem_range.mpr hl))
      · rw [if_pos (show densityNear i l z from hg)]
        exact Nat.cast_le.mpr (le_of_not_gt he)
      split_ifs <;> positivity
    rw [show q = z+1 from max_eq_right (by omega),Nat.cast_add,Nat.cast_one]
    unfold densityRadius at hj
    linarith only [hj,hd,Nat.lt_floor_add_one (1000*Real.log ((z:ℝ)+1)),ht,hh]
  have hq0 : 0 < q := by omega
  have he : 2*(q:ℝ)^2 ≤ Real.exp κ := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hs)
    rw [Real.exp_add,two_mul (Real.log q),Real.exp_add,Real.exp_log (by positivity),←sq]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (sq_nonneg _)
  exact (densityRank_good (m:=m) (w:=w) hm (by omega) hq' hq hu).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

end KacChapterSeven
