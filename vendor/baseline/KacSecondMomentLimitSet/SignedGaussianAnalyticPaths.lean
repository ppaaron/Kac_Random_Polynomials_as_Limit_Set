import KacFiniteMomentLimitSet.FilteredComplexJetRepresentation
import KacLimitSet2611.GaussianForwardSignedLaw

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem signed_gaussian_complex_paths_ae (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) :
    ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ σ : Bool,
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
        AnalyticAt ℂ (gaussianComplexSechSeries (signedKacCoefficients (β σ) g)) z) ∧
      (∀ u : ℝ, gaussianComplexSechSeries (signedKacCoefficients (β σ) g) (u : ℂ) =
        (gaussianRegularProcess (β σ * u) g : ℂ)) := by
  apply ae_all_iff.mpr
  intro σ
  have hPres := signedKacCoefficients_measurePreserving (hβ σ)
  filter_upwards [hPres.quasiMeasurePreserving.ae gaussianComplexSechSeries_analytic_ae,
    hPres.quasiMeasurePreserving.ae gaussianComplexSechSeries_real_agreement_ae,
    ae_gaussianRegularProcess_signed (hβ σ)] with g hAnalytic hReal hSign
  exact ⟨hAnalytic, fun u => (hReal u).trans (congrArg Complex.ofReal (hSign u))⟩

end KacSecondMomentLimitSet
