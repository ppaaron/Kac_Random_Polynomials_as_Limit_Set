import KacSecondMomentLimitSet.GaussianSignedProfileWitness
import KacSecondMomentLimitSet.AnalyticRobustRootProfile
import KacSecondMomentLimitSet.FiniteLagBandVector

set_option autoImplicit false

open Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem translate_closed_real_tube {a L b ρ : ℝ} {z : ℂ}
    (hz : z ∈ closedRealTube a (a+L) ρ) :
    z+(b : ℂ) ∈ closedRealTube (a+b) (a+b+L) ρ := by
  obtain ⟨u,hu,hzu⟩ := hz
  refine ⟨u+b,⟨by linarith only [hu.1],by linarith only [hu.2]⟩,?_⟩
  convert hzu using 1
  congr 1
  push_cast
  ring

def SignedLagBandCertificate {N : ℕ} (β : Bool → ℝ) (m : ℕ) (b a L c τ η ρ : ℝ)
    (v : Fin (N+1) → ℝ) : Prop :=
  ∀ s : Bool, AnalyticRobustRootProfile a L c τ η ρ
    (fun z => finiteLagBandComplexField (fun j => β s^(m+j.val)*v j) m (z+(b : ℂ)))

theorem signed_lag_band_profile_transfer {β : Bool → ℝ} {m N : ℕ}
    {b a L c τ κ c₀ ρ η : ℝ} {ξ g : ℕ → ℝ}
    (hWitness : GaussianSignedProfileWitness β b a L c τ κ c₀ ρ g)
    (hGaussianAnalytic : ∀ s : Bool, ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1/4 →
      AnalyticAt ℂ (gaussianComplexSechSeries (signedKacCoefficients (β s) g)) z)
    (hGaussianReal : ∀ s : Bool, ∀ u : ℝ,
      gaussianComplexSechSeries (signedKacCoefficients (β s) g) (u : ℂ) =
        (gaussianRegularProcess (β s*u) g : ℂ))
    (hStrip : ∀ z ∈ closedRealTube (a+b) (a+b+L) ρ, 0 ≤ z.re ∧ |z.im| ≤ 1/4)
    (hApprox : ∀ s : Bool, ∀ z ∈ closedRealTube (a+b) (a+b+L) ρ,
      ‖lagBandComplexField (signedKacCoefficients (β s) ξ) m N z-
        gaussianComplexSechSeries (signedKacCoefficients (β s) g) z‖ ≤ η)
    (hBudget : 2*η ≤ Real.exp (-c₀*L^κ)) :
    SignedLagBandCertificate β m b a L c τ η ρ (lagBandVector m N ξ) := by
  intro s
  obtain ⟨g₀,hProfile,hReal⟩ := hWitness s
  let F (z : ℂ) := lagBandComplexField (signedKacCoefficients (β s) ξ) m N (z+(b : ℂ))
  let G (z : ℂ) := gaussianComplexSechSeries (signedKacCoefficients (β s) g) (z+(b : ℂ))
  have hShift : ∀ z ∈ closedRealTube a (a+L) ρ,
      z+(b : ℂ) ∈ closedRealTube (a+b) (a+b+L) ρ := fun _ hz => translate_closed_real_tube hz
  have hF : AnalyticOnNhd ℂ F (closedRealTube a (a+L) ρ) := by
    intro z hz
    exact (lag_band_complex_field_analytic _ m N (hStrip _ (hShift z hz)).1 (hStrip _ (hShift z hz)).2).comp
      (f := fun w : ℂ => w+(b : ℂ)) (x := z)
      (analyticAt_id.add analyticAt_const)
  have hG : AnalyticOnNhd ℂ G (closedRealTube a (a+L) ρ) := by
    intro z hz
    exact (hGaussianAnalytic s _ (hStrip _ (hShift z hz)).1 (hStrip _ (hShift z hz)).2).comp
      (f := fun w : ℂ => w+(b : ℂ)) (x := z)
      (analyticAt_id.add analyticAt_const)
  have hFR : ∀ u ∈ Icc a (a+L), (F (u : ℂ)).im = 0 := by
    intro u hu
    simp only [F,←Complex.ofReal_add,lag_band_complex_field_real,Complex.ofReal_im]
  have hGR : ∀ u ∈ Icc a (a+L), G (u : ℂ) = (gaussianRegularProcess u g₀ : ℂ) := by
    intro u hu
    simp only [G,←Complex.ofReal_add,hGaussianReal s (u+b),hReal u]
  have hResult := analytic_robust_profile_of_gaussian hProfile hF hG
    (fun z hz => hApprox s _ (hShift z hz)) hFR hGR hBudget
  simpa only [F,finite_lag_band_signed_field_projection] using hResult

end KacSecondMomentLimitSet
