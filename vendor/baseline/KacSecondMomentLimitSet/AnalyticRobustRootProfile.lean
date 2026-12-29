import KacSecondMomentLimitSet.GaussianRobustProfile

set_option autoImplicit false

open Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

def AnalyticRobustRootProfile (a L c τ h ρ : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a (a+L) ρ) →
    (∀ z ∈ closedRealTube a (a+L) ρ, ‖H z‖ ≤ h) →
    (∀ u ∈ Icc a (a+L), (H (u : ℂ)).im = 0) →
    {u | u ∈ Icc a (a+L) ∧ (F (u : ℂ)).re+(H (u : ℂ)).re = 0}.Finite ∧
    (c-τ)*L ≤ ({u | u ∈ Icc a (a+L) ∧ (F (u : ℂ)).re+(H (u : ℂ)).re = 0}.ncard : ℝ) ∧
    ({u | u ∈ Icc a (a+L) ∧ (F (u : ℂ)).re+(H (u : ℂ)).re = 0}.ncard : ℝ) ≤ (c+τ)*L

theorem analytic_robust_profile_of_gaussian {a L c τ κ c₀ ρ h : ℝ}
    {g : ℕ → ℝ} (hProfile : GaussianRobustProfile a L c τ κ c₀ ρ g)
    {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (closedRealTube a (a+L) ρ))
    (hG : AnalyticOnNhd ℂ G (closedRealTube a (a+L) ρ))
    (hApprox : ∀ z ∈ closedRealTube a (a+L) ρ, ‖F z-G z‖ ≤ h)
    (hRealF : ∀ u ∈ Icc a (a+L), (F (u : ℂ)).im = 0)
    (hRealG : ∀ u ∈ Icc a (a+L), G (u : ℂ) = (gaussianRegularProcess u g : ℂ))
    (hBudget : 2*h ≤ Real.exp (-c₀*L^κ)) :
    AnalyticRobustRootProfile a L c τ h ρ F := by
  intro H hH hNorm hReal
  let J (z : ℂ) : ℂ := F z-G z+H z
  have hJ : AnalyticOnNhd ℂ J (closedRealTube a (a+L) ρ) := fun z hz =>
    ((hF z hz).sub (hG z hz)).add (hH z hz)
  have hBound : ∀ z ∈ closedRealTube a (a+L) ρ, ‖J z‖ ≤ Real.exp (-c₀*L^κ) := by
    intro z hz
    exact (norm_add_le (F z-G z) (H z)).trans ((add_le_add (hApprox z hz) (hNorm z hz)).trans
      (by linarith only [hBudget]))
  have hRealJ : ∀ u ∈ Icc a (a+L), (J (u : ℂ)).im = 0 := by
    intro u hu
    simp only [J,Complex.add_im,Complex.sub_im,hRealF u hu,hRealG u hu,Complex.ofReal_im,hReal u hu]
    ring
  have hSet : {u | u ∈ Icc a (a+L) ∧ gaussianRegularProcess u g+(J (u : ℂ)).re = 0} =
      {u | u ∈ Icc a (a+L) ∧ (F (u : ℂ)).re+(H (u : ℂ)).re = 0} := by
    ext u
    by_cases hu : u ∈ Icc a (a+L)
    · simp only [Set.mem_setOf_eq,hu,true_and,J,Complex.add_re,Complex.sub_re,hRealG u hu,Complex.ofReal_re]
      congr 1
      ring
    · simp only [Set.mem_setOf_eq,hu,false_and]
  have hResult := hProfile J hJ hBound hRealJ
  rwa [hSet] at hResult

theorem analytic_robust_root_profile_mono_noise {a L c τ h h' ρ : ℝ} {F : ℂ → ℂ}
    (hProfile : AnalyticRobustRootProfile a L c τ h ρ F) (hh : h' ≤ h) :
    AnalyticRobustRootProfile a L c τ h' ρ F := by
  intro H hH hBound hReal
  exact hProfile H hH (fun z hz => (hBound z hz).trans hh) hReal

end KacSecondMomentLimitSet
