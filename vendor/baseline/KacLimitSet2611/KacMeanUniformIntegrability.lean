import KacLimitSet2611.KacExpectedRootCount
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Convergence in probability upgrades to the required mean law under
uniform integrability of the actual normalized counts. -/
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace KacLimitSet2611

theorem iidKac_expected_div_log_tendsto_of_uniform_integrability
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : 0 < ∫ x : ℝ,x^2 ∂ν)
    {δ : ℝ} (hδ : 0<δ) (hMoment : Integrable (fun x : ℝ => |x|^(2+δ)) ν)
    (hui : UnifIntegrable (fun n ξ => normalizedRootCount ξ univ n) 1 (iidCoefficientMeasure ν)) :
    Tendsto (fun n : ℕ => kacExpectedRootCount ν n/Real.log (n:ℝ)) atTop (𝓝 (2/Real.pi)) := by
  let μ := iidCoefficientMeasure ν
  let f (n : ℕ) (ξ : ℕ → ℝ) := normalizedRootCount ξ univ n
  let c := (2:ℝ)/Real.pi
  have hm (n : ℕ) : Integrable (f n) μ := (integrable_kacRealRootCount (ν:=ν) n).div_const _
  have hC : Integrable (fun _ : ℕ → ℝ => c) μ := integrable_const _
  have hT := iidKac_total_tendstoInMeasure_of_finite_absolute_moment hme hsq hδ hMoment
  have hL : Tendsto (fun n => eLpNorm (f n - fun _ => c) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num : (1:ℝ≥0∞)≠∞)
      (fun n => (hm n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hC) hui hT
  have ht := tendsto_integral_of_L1' (fun _ => c) hC (Eventually.of_forall hm) hL
  have hI : (∫ _x : ℕ → ℝ,c ∂μ)=c := by rw [integral_const,probReal_univ,one_smul]
  rw [hI] at ht
  exact ht.congr (integral_normalizedRootCount_eq_expected_div_log ν)

end KacLimitSet2611
