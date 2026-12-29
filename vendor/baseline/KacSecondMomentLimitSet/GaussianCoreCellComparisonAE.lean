import KacSecondMomentLimitSet.GaussianDeletedCellIntervalComparison
import KacSecondMomentLimitSet.ForwardCoreGeometry
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_core_cell_comparison_ae {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η > 0, ∀ᵐ g ∂gaussianCoefficientMeasure, ∀ᶠ b : ℕ in atTop,
      ∀ X : ℂ → ℂ,
        (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z) →
        {u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
          (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite →
        ∀ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
          (∀ i ∉ F, ∀ z ∈ closedRealTube (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
            (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) (1 / 2000),
            ‖X z - gaussianComplexSechSeries g z‖ ≤ η) →
          ∃ B : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
            (B.card : ℝ) ≤ ζ * dyadicLogScale b + F.card ∧
            |({u | u ∈ Icc (3 * Real.log (dyadicLogScale b))
                (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ) -
              (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b))
                (3 * Real.log (dyadicLogScale b) + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)) g : ℝ)| ≤
              1 + (∑ i ∈ B, ({u | u ∈ Icc (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
                (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ)) +
                ∑ i ∈ B, (gaussianIntervalZeroCount (3 * Real.log (dyadicLogScale b) + (i.val : ℝ))
                  (3 * Real.log (dyadicLogScale b) + (i.val : ℝ) + 1) g : ℝ) := by
  obtain ⟨η, hη, hCompare⟩ := gaussian_deleted_cell_interval_comparison (by norm_num : (0 : ℝ) ≤ 1)
    hζ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2000) (by norm_num : (1 / 2000 : ℝ) ≤ 1 / 1000)
  refine ⟨η, hη, ?_⟩
  have hSum : Summable (fun b => 256 * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left 256
  apply ae_eventually_of_eventually_summable_exceptions _ _ hSum
  have hLeft : Tendsto (fun b : ℕ => 3 * Real.log (dyadicLogScale b)) atTop atTop :=
    (Real.tendsto_log_atTop.comp dyadicLogScale_tendsto).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  filter_upwards [eventually_forward_core_geometry (1 : ℕ+) (by norm_num : (0 : ℝ) ≤ 1 / 2000),
    hLeft.eventually (eventually_ge_atTop (2 : ℝ))] with b hGeometry hLeft
  obtain ⟨E, _hE, hP, hGood⟩ := hCompare (secondMomentCoreCellCount (dyadicLogScale b))
    (3 * Real.log (dyadicLogScale b)) (dyadicLogScale b) hLeft hGeometry.1
    (by simpa only [one_mul] using hGeometry.2.2.2.2)
  exact ⟨E, by simpa only [one_mul] using hP, hGood⟩

end KacSecondMomentLimitSet
