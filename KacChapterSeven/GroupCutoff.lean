import KacChapterSeven.RemovalSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem groupCutoff_time {L : ℝ} (hL : 30 ≤ L) (n : ℕ) :
    100*Real.log n < clusterTime L (10*gapHorizon L n) := by
  have hr := (rho_bounds hL).1
  have ha : 0 ≤ 2*rho L*Real.log n :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  have hh : Real.sqrt (2*rho L*Real.log n) < gapHorizon L n := by
    rw [gapHorizon,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hj := (Real.sq_sqrt ha).symm.trans_lt
    (pow_lt_pow_left₀ hh (Real.sqrt_nonneg _) (by decide : 2 ≠ 0))
  have he : 2*rho L*((4.1+4*L)/2)=1 := by
    have : 0 < 4*L+4.1 := by linarith
    unfold rho
    field_simp
    ring
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 2*rho L)
  unfold clusterTime
  push_cast
  linarith only [hj,hr,congrArg (fun t => t*((10*(gapHorizon L n:ℝ))*(10*gapHorizon L n+1))) he,
    Nat.cast_nonneg (α:=ℝ) (gapHorizon L n)]

theorem groupCutoff_active {L : ℝ} {m b : Path} {n i j : ℕ} {w : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hn : 3 ≤ n) (hv : validMarks (byLayer w))
    (ha : w ∉ advanceFailure m n 6) (hj : j ≤ n) (hf : flagAt (i,j) w = 1) :
    i < groupCutoff L n := by
  have he := advance_max hv ha hj hf
  have hx : Real.log ((j:ℝ)+1) ≤ 2*Real.log n := by
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hl := Real.log_le_log (by positivity) (show (j:ℝ)+1 ≤ n^2 by nlinarith)
    rwa [Real.log_pow,Nat.cast_ofNat] at hl
  by_contra! hh
  have ht := sixty_mono hp hL hh
  rw [groupCutoff,cluster_time_eq hp] at ht
  have hs := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hs
  unfold leadDistance advanceBound at he
  linarith only [he,hx,hs,groupCutoff_time hL n,Real.log_natCast_nonneg n]

theorem removal_group_cost {L : ℝ} {n M : ℕ} {m : Path}
    (hm : ∀ i, 2 ≤ m i) (hM : 10^16 ≤ M)
    (hh : (groupCutoff L n:ℝ) ≤ 1000*rho L*Real.log n) :
    ExponentialCost (tableLaw m) (removalCost m M (groupCutoff L n) n) 384 (groupBudget L n) := by
  have hm' : (10:ℝ)^16 ≤ M := by exact_mod_cast hM
  have he : Real.exp (-(Real.log M)/2) ≤ 1/100000000 := by
    rw [neg_div,Real.exp_neg,Real.exp_half,Real.exp_log (by linarith : (0:ℝ) < M),
      one_div,inv_le_inv₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  refine (removal_cost_bound hm M _ _).enlarge ?_
  unfold groupBudget
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (groupCutoff L n)),hh,
    Nat.cast_nonneg (α:=ℝ) (groupCutoff L n)]

end KacChapterSeven
