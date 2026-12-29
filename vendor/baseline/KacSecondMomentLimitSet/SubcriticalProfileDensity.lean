import KacLimitSet2611.PressureCritical

set_option autoImplicit false

open Set

namespace KacSecondMomentLimitSet

theorem exists_subcritical_profile_density {a : ℝ} (ha : a < KacLimitSet2611.kacCriticalLevel) :
    ∃ c s : ℝ, a < c ∧ 0 < c ∧ 0 < s ∧
      deriv KacLimitSet2611.kacPressure s = c ∧
      0 < c*s-KacLimitSet2611.kacPressure s ∧ c*s-KacLimitSet2611.kacPressure s < 1 := by
  open KacLimitSet2611 in
  obtain ⟨c,hc,hc₁⟩ := exists_between (max_lt ha kacCriticalLevel_gt)
  have hcBase : 1/Real.pi < c := (le_max_right _ _).trans_lt hc
  have hcPos : 0 < c := (div_pos zero_lt_one Real.pi_pos).trans hcBase
  obtain ⟨s,⟨hs,hTilt⟩,_⟩ := existsUnique_positive_tilt hcBase
  have hCost := strictMonoOn_kacTiltCost (show (0 : ℝ) ∈ Ici 0 by simp) hs.le hs
  rw [kacTiltCost_zero] at hCost
  have hRate := kacUpperRate_lt_one_of_lt_critical hc₁
  rw [kacUpperRate_eq_tilt hs.le hTilt] at hRate
  refine ⟨c,s,(le_max_left _ _).trans_lt hc,hcPos,hs,hTilt,?_,ENNReal.ofReal_lt_one.mp hRate⟩
  simpa only [kacTiltCost,hTilt,mul_comm] using hCost

end KacSecondMomentLimitSet
