import KacSecondMomentLimitSet.MaskedGrowingBlockBounds
import KacSecondMomentLimitSet.GeometricBlockScales

set_option autoImplicit false

open MeasureTheory KacLimitSet2611

namespace KacSecondMomentLimitSet

noncomputable def geometricOriginalPath (m₀ : ℕ+)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) : ℕ → ℝ :=
  originalGrowingPath (geometricBlockLength_pos m₀.pos) z

noncomputable def geometricGaussianPath (m₀ : ℕ+)
    (z : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) : ℕ → ℝ :=
  gaussianGrowingPath (geometricBlockLength_pos m₀.pos) z

theorem geometricOriginalPath_preserving {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hFirst : Q.map Prod.fst = iidCoefficientMeasure ν) (m₀ : ℕ+) :
    MeasurePreserving (geometricOriginalPath m₀) (Measure.infinitePi (fun _ : ℕ => Q)) (iidCoefficientMeasure ν) :=
  originalGrowingPath_preserving hFirst (geometricBlockLength_pos m₀.pos)

theorem geometricGaussianPath_preserving
    {Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))} [IsProbabilityMeasure Q]
    (hSecond : Q.map Prod.snd = gaussianCoefficientMeasure) (m₀ : ℕ+) :
    MeasurePreserving (geometricGaussianPath m₀) (Measure.infinitePi (fun _ : ℕ => Q)) gaussianCoefficientMeasure :=
  gaussianGrowingPath_preserving hSecond (geometricBlockLength_pos m₀.pos)

end KacSecondMomentLimitSet
