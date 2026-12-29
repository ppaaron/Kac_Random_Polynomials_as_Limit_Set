import KacLimitSet2611.KacFiniteExponentialMomentLimsup

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem exists_gaussian_polynomial_reference_coupling :
    ∃ m : Measure KacExteriorCouplingSpace, IsProbabilityMeasure m ∧
      ∃ (X : KacExteriorCouplingSpace → ℕ → ℝ) (G : KacExteriorCouplingSpace → ℤ → ℝ),
        MeasurePreserving X m gaussianCoefficientMeasure ∧
        MeasurePreserving G m gaussianBilateralMeasure ∧
        ∀ᵐ ω ∂m, Tendsto (fun n : ℕ => normalizedRootCount (X ω) {x | 1 < |x|} n -
          (gaussianDegreeExteriorZeroCount n (kacMainWindowStart (15 / 16) n)
            (gaussianFiniteCoreEndpoint n) (G ω) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨m, hm, X, G, hX, hG, _hInner, hEnd, hOrigin, hMain⟩ :=
    exists_kac_exterior_window_coupling_of_exponential_moment hasAbsoluteExponentialMoment_standardGaussian
      integral_id_gaussianReal integral_standardGaussian_sq
  letI : IsProbabilityMeasure m := hm
  refine ⟨m, hm, X, G, ?_, hG, ?_⟩
  · simpa only [iidCoefficientMeasure_gaussian] using hX
  · filter_upwards [hEnd, hOrigin, hMain] with ω hEnd hOrigin hMain
    have hOld := tendsto_kacExterior_sub_main_of_origin_and_endpoints
      ((tendsto_kacMainWindowStart_atTop (by norm_num : (0 : ℝ) < 15 / 16)).eventually
        (eventually_gt_atTop (0 : ℝ))) hOrigin hEnd
    have h := hOld.add hMain
    simpa only [sub_add_sub_cancel, zero_add] using h

end KacFiniteMomentLimitSet
