import KacLimitSet2611.FiniteGaussianMeanBridge

/-! The Gaussian mean coordinate and the independent residual vector form
the standard product law on the vector used by the mean bridge. -/
open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem measurePreserving_gaussianCons (d : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin d → ℝ) => Fin.cons p.1 p.2)
      ((gaussianReal 0 1).prod (standardGaussianFinProduct d)) (standardGaussianFinProduct (d+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have hm := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d+1) => gaussianReal 0 1) 0).symm e
  unfold standardGaussianFinProduct
  rw [Measure.infinitePi_eq_pi,Measure.infinitePi_eq_pi]
  convert hm using 1
  funext p i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

end KacLimitSet2611

