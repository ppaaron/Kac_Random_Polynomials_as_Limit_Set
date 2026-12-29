import KacLimitSet2611.GaussianZeroSeriesBridge
import KacFiniteMomentLimitSet.MeasurableAeException
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

noncomputable def gaussianRationalPath (g : ℕ → ℝ) (q : ℚ) : ℝ := gaussianRegularProcess (q : ℝ) g

theorem measurable_gaussianRationalPath : Measurable gaussianRationalPath :=
  measurable_pi_lambda _ (fun q => measurable_gaussianRegularProcess (q : ℝ))

theorem gaussian_rational_path_injective_of_regular
    {g h : ℕ → ℝ}
    (hG : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ g).radius)
    (hH : 1 ≤ (FormalMultilinearSeries.ofScalars ℝ h).radius)
    (hGSeries : ∀ u : ℝ, gaussianRegularProcess u g = (Real.cosh u)⁻¹*gaussianPowerSeries g (Real.tanh u))
    (hHSeries : ∀ u : ℝ, gaussianRegularProcess u h = (Real.cosh u)⁻¹*gaussianPowerSeries h (Real.tanh u))
    (hPath : gaussianRationalPath g = gaussianRationalPath h) : g = h := by
  have hReal : (fun u => gaussianRegularProcess u g) = (fun u => gaussianRegularProcess u h) :=
    Rat.denseRange_cast.equalizer (gaussianRegularProcess_continuous g) (gaussianRegularProcess_continuous h) hPath
  have hSeries (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : gaussianPowerSeries g x = gaussianPowerSeries h x := by
    have he := congrFun hReal (Real.artanh x)
    rw [hGSeries,hHSeries,Real.tanh_artanh hx] at he
    exact mul_left_cancel₀ (inv_ne_zero (Real.cosh_pos (Real.artanh x)).ne') he
  have hNear : gaussianPowerSeries g =ᶠ[𝓝 (0 : ℝ)] gaussianPowerSeries h := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hSeries x hx
  have hGF : HasFPowerSeriesAt (gaussianPowerSeries g) (FormalMultilinearSeries.ofScalars ℝ g) 0 := by
    rw [gaussianPowerSeries_eq_formal]
    exact ((FormalMultilinearSeries.ofScalars ℝ g).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hG)).hasFPowerSeriesAt
  have hHF : HasFPowerSeriesAt (gaussianPowerSeries h) (FormalMultilinearSeries.ofScalars ℝ h) 0 := by
    rw [gaussianPowerSeries_eq_formal]
    exact ((FormalMultilinearSeries.ofScalars ℝ h).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hH)).hasFPowerSeriesAt
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ (hGF.eq_formalMultilinearSeries (hHF.congr hNear.symm))

theorem exists_full_gaussian_rational_path_injection :
    ∃ S : Set (ℕ → ℝ), MeasurableSet S ∧ gaussianCoefficientMeasure Sᶜ = 0 ∧ InjOn gaussianRationalPath S := by
  obtain ⟨E,hE,hNull,hGood⟩ := measurable_exception_of_ae (gaussianPowerSeries_radius_ae.and gaussianRegularProcess_powerSeries_ae)
  refine ⟨Eᶜ,hE.compl,by simpa only [compl_compl] using hNull,?_⟩
  intro g hg h hh hEq
  exact gaussian_rational_path_injective_of_regular (hGood g hg).1 (hGood h hh).1
    (hGood g hg).2 (hGood h hh).2 hEq

end KacSecondMomentLimitSet
