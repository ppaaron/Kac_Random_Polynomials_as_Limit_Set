import KacFiniteMomentLimitSet.ComplexKacKernel
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Polynomial Set KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem analyticAt_real_polynomial_sech_section (P : ℝ[X]) {z : ℂ}
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    AnalyticAt ℂ (fun w => (Complex.cosh w)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh w)) z := by
  have hC := complex_cosh_strip_ne_zero hx hy
  have hT : AnalyticAt ℂ Complex.tanh z := Complex.analyticAt_sinh.div Complex.analyticAt_cosh hC
  have hP : AnalyticAt ℂ (fun w => P.eval₂ Complex.ofRealHom (Complex.tanh w)) z := by
    simpa only [Polynomial.aeval_def] using hT.aeval_polynomial P
  exact (Complex.analyticAt_cosh.inv hC).mul hP

theorem analyticOnNhd_real_polynomial_sech_section (P : ℝ[X]) {a b ρ : ℝ}
    (hStrip : ∀ z ∈ closedRealTube a b ρ, 0 ≤ z.re ∧ |z.im| ≤ 1 / 4) :
    AnalyticOnNhd ℂ (fun w => (Complex.cosh w)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh w)) (closedRealTube a b ρ) :=
  fun z hz => analyticAt_real_polynomial_sech_section P (hStrip z hz).1 (hStrip z hz).2

end KacSecondMomentLimitSet
