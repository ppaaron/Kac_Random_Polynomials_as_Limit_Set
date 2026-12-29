import KacChapterSeven.TrialScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem powerCount_gain {q r J : ℝ} (hq : 0 < q) (hr : 0 < r) (hj : J < 0)
    (he : 0 < r + q*J) :
    Tendsto (fun K : ℕ => (powerCount r K:ℝ)*(powerCount q K:ℝ)^J) atTop atTop := by
  have h := ((tendsto_rpow_atTop he).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const (show (0:ℝ) < 2 by norm_num)
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [powerCount_lo hr,eventually_gt_atTop 0,
    (powerCount_growth hq).eventually (eventually_gt_atTop 0)] with K hK hn hm
  dsimp only [Function.comp_apply]
  rw [Real.rpow_add (by positivity), Real.rpow_mul (by positivity),mul_div_right_comm]
  apply mul_le_mul hK _ (by positivity) (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (powerCount_le q K) hj.le

theorem rare_window_limit {q c s η δ ε : ℝ} {m : ℕ} (hm : 0 < m) (ha : 0 ≤ c) (hs : 0 < s)
    (htilt : deriv kacPressure s=c) (hJ : 1 < c*s-kacPressure s) (hJ' : c*s-kacPressure s < 2)
    (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+c/m)+δ ≤ ε/8) (hq : 1/2 ≤ q) (hq' : q < fraction)
    (hgain : fraction*(c*s-kacPressure s+3*ε) < 1) :
    Tendsto (fun K => gaussianBilateralMeasure.real (trialBelow K (powerCount q K) (c-η)))
      atTop (𝓝 0) := by
  let J := c*s-kacPressure s
  let r := 1-fraction
  have hf : 0 < fraction := by norm_num [fraction]
  have hr : 0 < r := by norm_num [r,fraction]
  have hrq : r ≤ q := le_trans (by norm_num [r,fraction]) hq
  have hq₁ : 0 < q := by linarith only [hq]
  have hj : 1-J-3*ε < 0 := by unfold J; linarith only [hJ,hε]
  have he : 0 < r+q*(1-J-3*ε) := by
    have hu := mul_le_mul_of_nonpos_right hq'.le hj.le
    unfold r J at *
    linarith only [hu,hgain]
  have h := (powerCount_gain hq₁ hr hj he).atTop_div_const (lagCost_pos J)
  have hv := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).add
    (powerCount_miss_limit hq₁ hrq)
  rw [add_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [(powerCount_growth hq₁).eventually
    (trial_below_bound hm ha hs htilt hJ hJ' hη hδ hε hslack),
    powerCount_fit (show q+r < 1 by unfold r; linarith only [hq'])] with K hK hb
  apply (hK _ _ hb).trans_eq
  dsimp only [Function.comp_apply]
  rw [neg_mul, ←mul_div_assoc]

end KacChapterSeven
