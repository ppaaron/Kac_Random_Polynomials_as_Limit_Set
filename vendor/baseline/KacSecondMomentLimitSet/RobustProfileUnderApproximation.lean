import KacSecondMomentLimitSet.AnalyticRobustRootProfile

set_option autoImplicit false

open Set KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem robust_root_profile_under_analytic_approximation {a L c τ h ρ : ℝ} {F G : ℂ → ℂ}
    (hProfile : AnalyticRobustRootProfile a L c τ h ρ F)
    (hF : AnalyticOnNhd ℂ F (closedRealTube a (a+L) ρ))
    (hG : AnalyticOnNhd ℂ G (closedRealTube a (a+L) ρ))
    (hApprox : ∀ z ∈ closedRealTube a (a+L) ρ, ‖G z-F z‖ ≤ h)
    (hRealF : ∀ u ∈ Icc a (a+L), (F (u : ℂ)).im = 0)
    (hRealG : ∀ u ∈ Icc a (a+L), (G (u : ℂ)).im = 0) :
    {u | u ∈ Icc a (a+L) ∧ (G (u : ℂ)).re = 0}.Finite ∧
      (c-τ)*L ≤ ({u | u ∈ Icc a (a+L) ∧ (G (u : ℂ)).re = 0}.ncard : ℝ) ∧
      ({u | u ∈ Icc a (a+L) ∧ (G (u : ℂ)).re = 0}.ncard : ℝ) ≤ (c+τ)*L := by
  let H (z : ℂ) : ℂ := G z-F z
  have hH : AnalyticOnNhd ℂ H (closedRealTube a (a+L) ρ) := fun z hz => (hG z hz).sub (hF z hz)
  have hRealH : ∀ u ∈ Icc a (a+L), (H (u : ℂ)).im = 0 := by
    intro u hu
    simp only [H,Complex.sub_im,hRealG u hu,hRealF u hu,sub_self]
  have h := hProfile H hH hApprox hRealH
  have hSet : {u | u ∈ Icc a (a+L) ∧ (F (u : ℂ)).re+(H (u : ℂ)).re = 0} =
      {u | u ∈ Icc a (a+L) ∧ (G (u : ℂ)).re = 0} := by
    have hId (u : ℝ) : (F (u : ℂ)).re+((G (u : ℂ)).re-(F (u : ℂ)).re) = (G (u : ℂ)).re := by ring
    simp only [H,Complex.sub_re,hId]
  rwa [hSet] at h

end KacSecondMomentLimitSet
