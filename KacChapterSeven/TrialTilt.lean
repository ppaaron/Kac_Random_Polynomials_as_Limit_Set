import KacChapterSeven.TrialAsymptotic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem supercritical_tilt {c : ℝ} (hc : d < c) (hr : fraction*kacRate c < 1) :
    ∃ s ε : ℝ, 0 < s ∧ deriv kacPressure s = c ∧
      1 < c*s-kacPressure s ∧ c*s-kacPressure s < 2 ∧
      0 < ε ∧ fraction*(c*s-kacPressure s+3*ε) < 1 := by
  obtain ⟨s,⟨hs,ht⟩,_⟩ := existsUnique_positive_tilt (d_gt_mean.trans hc)
  have hx : kacCriticalTilt < s := by
    by_contra! hh
    have hn := strictMonoOn_deriv_kacPressure.monotoneOn hs.le kacCriticalTilt_spec.1.le hh
    rw [ht] at hn
    exact hc.not_ge hn
  have h₁ : 1 < c*s-kacPressure s := by
    have h := strictMonoOn_kacTiltCost kacCriticalTilt_spec.1.le hs.le hx
    rw [kacCriticalTilt_spec.2,kacTiltCost,ht,mul_comm s] at h
    exact h
  rw [kacRate,kacUpperRate_eq_tilt hs.le ht,ENNReal.toReal_ofReal
    (positive_tilt_rate hs ht).le] at hr
  let ε := (1-fraction*(c*s-kacPressure s))/6
  have he : 0 < ε := by unfold ε; linarith only [hr]
  refine ⟨s,ε,hs,ht,h₁,?_,he,?_⟩
  · unfold fraction at hr
    linarith only [hr]
  · have heq : 6*ε = 1-fraction*(c*s-kacPressure s) := by unfold ε; ring
    have hh : fraction*ε ≤ ε := mul_le_of_le_one_left he.le (by norm_num [fraction])
    linarith only [heq,hh,he]

theorem supercritical_gaussian_miss {q c b : ℝ} (hc : d < c) (hr : fraction*kacRate c < 1)
    (hq : 1/2 ≤ q) (hq' : q < fraction) (hb : b < c) :
    Tendsto (fun K => gaussianBilateralMeasure.real (trialBelow K (powerCount q K) b))
      atTop (𝓝 0) := by
  obtain ⟨s,ε,hs,ht,h₁,h₂,he,hg⟩ := supercritical_tilt hc hr
  let η := min (c-b) (ε/(32*s))
  have hη : 0 < η := lt_min (sub_pos.mpr hb) (by positivity)
  have hη₁ : b ≤ c-η := by unfold η; linarith only [min_le_left (c-b) (ε/(32*s))]
  have hη₂ := (le_div_iff₀ (by positivity : 0 < 32*s)).mp
    (min_le_right (c-b) (ε/(32*s)))
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop c).eventually
      (ge_mem_nhds (show (0:ℝ) < ε/(32*s) by positivity)))).exists
  have hm₁ := (le_div_iff₀ (by positivity : 0 < 32*s)).mp hm'
  have hslack : s*(η+c/m)+ε/32 ≤ ε/8 := by
    unfold η
    linarith only [hη₂,hm₁,he]
  have ha : 0 ≤ c := by linarith only [mean_bounds.1,d_gt_mean,hc]
  have h := rare_window_limit hm ha hs ht h₁ h₂ hη (by positivity) he hslack hq hq' hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [(tendsto_gaussianBlockWindow_atTop.comp
    (powerCount_growth (show 0 < q by linarith))).eventually (eventually_ge_atTop 0)] with K hK
  exact measureReal_mono (fun _ hu n hn hn' => (hu n hn hn').trans_le
    (mul_le_mul_of_nonneg_right hη₁ hK))

end KacChapterSeven
