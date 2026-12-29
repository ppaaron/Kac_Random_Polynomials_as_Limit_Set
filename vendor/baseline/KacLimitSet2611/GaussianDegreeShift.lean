import KacLimitSet2611.GaussianDegreeProcess

/-! The common-sample shift identity splits later degrees into the old
analytic process and a finite sum of new coefficients. -/

open MeasureTheory Filter
open scoped BigOperators

namespace KacLimitSet2611

theorem gaussianDegree_series_summable_ae :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ n : ℤ, ∀ t : ℝ,
      Summable (fun j => gaussianBackwardCoefficients n ω j*(Real.tanh t)^j) := by
  apply ae_all_iff.mpr
  intro n
  have h : ∀ᵐ η ∂gaussianBilateralMeasure.map (gaussianBackwardCoefficients n), ∀ t : ℝ,
      Summable (fun j => η j*(Real.tanh t)^j) := by
    rw [gaussianBackwardCoefficients_map]
    exact gaussianPowerSeries_absolute_ae.mono (fun _ h t =>
      (h (Real.tanh t) (Real.abs_tanh_lt_one t)).of_norm)
  exact ae_of_ae_map (measurable_gaussianBackwardCoefficients n).aemeasurable h

theorem gaussianDegree_shift_expansion_ae :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ (n : ℤ) (h : ℕ) (t : ℝ),
      gaussianDegreeProcess (n+(h:ℤ)) t ω =
        (Real.tanh t)^h * gaussianDegreeProcess n t ω +
          (Real.cosh t)⁻¹ * ∑ j ∈ Finset.range h,
            ω (n+(h:ℤ)-(j:ℤ))*(Real.tanh t)^j := by
  filter_upwards [gaussianDegreeProcess_eq_series_ae, gaussianDegree_series_summable_ae] with ω he hs
  intro n h t
  rw [he (n+(h:ℤ)) t, he n t]
  unfold gaussianPowerSeries
  rw [← (hs (n+(h:ℤ)) t).sum_add_tsum_nat_add h]
  have ht : (fun j : ℕ => gaussianBackwardCoefficients (n+(h:ℤ)) ω (j+h)*(Real.tanh t)^(j+h)) =
      fun j => (Real.tanh t)^h*(gaussianBackwardCoefficients n ω j*(Real.tanh t)^j) := by
    funext j
    have hi : n+(h:ℤ)-((j+h:ℕ):ℤ) = n-(j:ℤ) := by omega
    simp only [gaussianBackwardCoefficients, hi, pow_add]
    ring
  rw [ht, tsum_mul_left]
  simp only [gaussianBackwardCoefficients]
  ring

end KacLimitSet2611
