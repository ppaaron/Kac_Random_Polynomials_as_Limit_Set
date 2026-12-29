import Mathlib

set_option autoImplicit false

/-! Exact algebra and integral bookkeeping in (B.61). In particular, dropping
the truncation bias without a quantitative estimate is not allowed. -/

open MeasureTheory

namespace KacFiniteMomentLimitSet

theorem centered_residual_identity (x η retained μ t : ℝ)
    (residualMean : ℝ) (hMean : residualMean = -t - μ) :
    x = (η - μ) + ((x - retained - η) - residualMean) + retained - t := by
  rw [hMean]
  ring

theorem integrated_residual_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y R : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hR : Integrable R P) (hMean : (∫ ω, X ω ∂P) = 0) :
    (∫ ω, (X ω - R ω - Y ω) ∂P) = -(∫ ω, R ω ∂P) - (∫ ω, Y ω ∂P) := by
  have hXR : Integrable (fun ω => X ω - R ω) P := hX.sub hR
  rw [integral_sub hXR hY, integral_sub hX hR, hMean]
  ring

theorem retained_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y R : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hR : Integrable R P) (hMean : (∫ ω, X ω ∂P) = 0) (ω : Ω) :
    X ω = (Y ω - ∫ z, Y z ∂P) +
      ((X ω - R ω - Y ω) - ∫ z, (X z - R z - Y z) ∂P) + R ω - ∫ z, R z ∂P := by
  exact centered_residual_identity _ _ _ _ _ _ (integrated_residual_mean hX hY hR hMean)

end KacFiniteMomentLimitSet
