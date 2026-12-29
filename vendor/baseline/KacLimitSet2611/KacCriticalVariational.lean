import KacLimitSet2611.PressureCritical

/-! The tangency and variational characterization of the critical
zero density in Section 5.3. -/
open Set

namespace KacLimitSet2611

theorem kacCriticalTilt_tangent :
    kacPressure kacCriticalTilt=kacCriticalLevel*kacCriticalTilt-1 ∧
    deriv kacPressure kacCriticalTilt=kacCriticalLevel := by
  have h := kacCriticalTilt_spec.2
  unfold kacTiltCost at h
  change kacPressure kacCriticalTilt=deriv kacPressure kacCriticalTilt*kacCriticalTilt-1 ∧ _
  exact ⟨by linarith only [h, mul_comm (deriv kacPressure kacCriticalTilt) kacCriticalTilt],rfl⟩

theorem kacCriticalLevel_isLeast_variational :
    IsLeast ((fun θ : ℝ => (1+kacPressure θ)/θ) '' Ioi 0) kacCriticalLevel := by
  constructor
  · refine ⟨kacCriticalTilt,kacCriticalTilt_spec.1,?_⟩
    change (1+kacPressure kacCriticalTilt)/kacCriticalTilt=kacCriticalLevel
    rw [kacCriticalTilt_tangent.1]
    field_simp [kacCriticalTilt_spec.1.ne']
    ring
  · rintro _ ⟨θ,hθ,rfl⟩
    have hp : 0<θ := hθ
    have h := tilt_maximizes_kacRate kacCriticalTilt_spec.1.le hp.le
      (show deriv kacPressure kacCriticalTilt=kacCriticalLevel from rfl)
    rw [kacCriticalTilt_tangent.1] at h
    exact (le_div_iff₀ hp).mpr (by linarith only [h])

end KacLimitSet2611
