import KacChapterSeven.PressureBounds
import KacChapterSeven.PaperStatements

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def fraction : ℝ := 32000/32001

def shortGain (c : ℝ) : ℝ := fraction/π + fraction*c + 0.999*(1-fraction)

theorem mean_bounds : 0.318 < 1/π ∧ 1/π < 0.31831 := by
  rw [lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem pressure_ratio_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    kacPressure a / a ≤ kacPressure b / b := by
  have hb := ha.trans_le hab
  have he := strictConvexOn_kacPressure.convexOn.monotoneOn_slope_gt
    (show (0:ℝ) ∈ Ici 0 by simp) ⟨ha.le,ha⟩ ⟨hb.le,hb⟩ hab
  simpa only [slope_def_field,kacPressure_zero,sub_zero] using he

theorem critical_bracket : 2.33 < kacCriticalTilt ∧ kacCriticalTilt < 2.36 := by
  have hc := kacCriticalTilt_spec.1
  constructor
  · by_contra! h
    have he := strictMonoOn_kacTiltCost.monotoneOn hc.le
      (show (2.33:ℝ) ∈ Ici 0 by norm_num) h
    linarith only [cost_bracket.1,kacCriticalTilt_spec.2,he]
  · by_contra! h
    have he := strictMonoOn_kacTiltCost.monotoneOn
      (show (2.36:ℝ) ∈ Ici 0 by norm_num) hc.le h
    linarith only [cost_bracket.2,kacCriticalTilt_spec.2,he]

/-- (C.7). The coarser tilt bracket suffices for both strict inequalities. -/
theorem inward_margins :
    4.1 * (1/π) < 1.306 ∧
    4.06 < 4.1 * (1/π + kacPressure kacCriticalTilt / kacCriticalTilt) := by
  have hr := pressure_ratio_mono (by norm_num) critical_bracket.1.le
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2.33)] at hr
  constructor <;> linarith only [mean_bounds.1,mean_bounds.2,hr,p233]

/-- A single strictly subcritical shortened-window density suffices even
with the stated 10⁻⁸ margin. This avoids taking an inverse-rate limit. -/
theorem outward_gain_exists : ∃ c : ℝ,
    d < c ∧ fraction * kacRate c < 1 ∧ 1/π + d + 1/10^8 < shortGain c := by
  obtain ⟨u,hu,hcost⟩ := intermediate_value_Icc (by norm_num : (2.33:ℝ) ≤ 2.36)
    (continuousOn_kacTiltCost.mono (fun x hx => (by norm_num : (0:ℝ) ≤ 2.33).trans hx.1))
    (show (1.000031249:ℝ) ∈ Icc (kacTiltCost 2.33) (kacTiltCost 2.36) by
      constructor <;> linarith only [cost_bracket.1,cost_bracket.2])
  have hp : 0 < u := by linarith [hu.1]
  have hcu : kacCriticalTilt < u := by
    by_contra! h
    have he := strictMonoOn_kacTiltCost.monotoneOn hp.le kacCriticalTilt_spec.1.le h
    linarith only [he,kacCriticalTilt_spec.2,hcost]
  let c := deriv kacPressure u
  refine ⟨c,strictMonoOn_deriv_kacPressure kacCriticalTilt_spec.1.le hp.le hcu,?_,?_⟩
  · have he : c*u-kacPressure u = 1.000031249 := by
      rw [mul_comm]
      exact hcost
    rw [kacRate, kacUpperRate_eq_tilt hp.le (show deriv kacPressure u = c by rfl), he,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num [fraction]
  · have hr := pressure_ratio_mono hp hu.2
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2.36)] at hr
    have hr' : kacPressure u ≤ 0.6802 * u := (div_le_iff₀ hp).mp (by linarith only [hr,p236.2])
    have hc : u*c-kacPressure u = 1.000031249 := hcost
    have hd : d*u-kacPressure u ≤ 1 := by
      have h := tilt_maximizes_kacRate kacCriticalTilt_spec.1.le hp.le
        (show deriv kacPressure kacCriticalTilt = d by rfl)
      have h' : kacCriticalTilt*d-kacPressure kacCriticalTilt = 1 := kacCriticalTilt_spec.2
      linarith only [h,h']
    have hg : d - fraction*c ≤ (1-fraction)*0.6802 + 0.000000001 := by
      apply le_of_mul_le_mul_right _ hp
      unfold fraction
      linarith only [hu.1,hr',hc,hd]
    unfold shortGain fraction at *
    rw [show (32000/32001:ℝ)/π = 32000/32001*(1/π) by ring]
    linarith only [hg,mean_bounds.2]

end KacChapterSeven
