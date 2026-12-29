import KacFiniteMomentLimitSet.GaussianComplexEuler

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem gaussianComplexSechSeries_analytic_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ z : ℂ,
      0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ (gaussianComplexSechSeries sample) z := by
  filter_upwards [filteredGaussianRaw_analytic_ae] with sample hRaw
  intro z hRe hIm
  exact (hRaw 1 z hRe hIm).div Complex.analyticAt_cosh (complex_cosh_strip_ne_zero hRe hIm)

theorem filteredGaussianComplexProcess_eq_jet_sum_ae :
    ∀ᵐ sample ∂gaussianCoefficientMeasure, ∀ k : ℕ, ∀ P : ℝ[X], P.natDegree ≤ k →
      ∀ z : ℂ, 0 < z.re → |z.im| < 1 / 4 →
        filteredGaussianComplexProcess P sample z =
          ∑ q : Fin (k + 1), filteredComplexJetCoefficient k P q.val z *
            iteratedDeriv q.val (gaussianComplexSechSeries sample) z := by
  filter_upwards [filteredGaussianComplexProcess_eq_Euler_ae, gaussianComplexSechSeries_analytic_ae]
    with sample hEuler hBase
  intro k P hDegree z hRe hIm
  exact (hEuler k P hDegree z hRe hIm).trans
    (filteredJetPerturbation_eq_polynomialEuler k P (hBase z hRe.le hIm.le)
      (complex_cosh_strip_ne_zero hRe.le hIm.le)).symm

end KacFiniteMomentLimitSet
