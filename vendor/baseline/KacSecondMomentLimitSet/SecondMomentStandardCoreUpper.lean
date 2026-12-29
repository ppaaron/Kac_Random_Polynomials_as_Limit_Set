import KacSecondMomentLimitSet.SecondMomentCoreArrayUpper
import KacSecondMomentLimitSet.CoreUnitWindow
import KacLimitSet2611.KacPrefixReversal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_standard_core_array_ae_upper
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℕ → ℝ) (hW : ∀ n, MeasurePreserving (W n) P (iidCoefficientMeasure ν))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      signedPolynomialWindowCount (W n sample) n (3 * Real.log (dyadicLogScale b))
        (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ≤
          (kacCriticalLevel + ε) * dyadicLogScale b := by
  apply second_moment_core_array_ae_upper hM hMean hSecond W hW
    (fun b => secondMomentCoreCellCount (dyadicLogScale b)) (fun b => 3 * Real.log (dyadicLogScale b))
    (A := 1) (by norm_num) hε
  filter_upwards [dyadicLogScale_tendsto.eventually secondMomentCoreCellCount_geometry,
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with b hGeom hT
  exact ⟨hGeom.1.trans (by linarith only [hT]), le_rfl, hGeom.2.1⟩

theorem second_moment_reversed_core_ae_upper
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      signedPolynomialWindowCount (reverseCoefficientPrefix n ξ) n (3 * Real.log (dyadicLogScale b))
        (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ≤
          (kacCriticalLevel + ε) * dyadicLogScale b :=
  second_moment_standard_core_array_ae_upper hM hMean hSecond reverseCoefficientPrefix
    (fun n => measurePreserving_reverseCoefficientPrefix ν n) hε

end KacSecondMomentLimitSet
