import KacFiniteMomentLimitSet.OutlierAmplitude

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem logarithmicOutlierCost_unit_phase {α : ℝ} (hα : |α| = 1) (L : ℝ) (i : ℕ) (x : ℝ) :
    logarithmicOutlierCost L i (α * x) = logarithmicOutlierCost L i x := by
  simp only [logarithmicOutlierCost, outlierCost, abs_mul, hα, one_mul]

end KacFiniteMomentLimitSet
