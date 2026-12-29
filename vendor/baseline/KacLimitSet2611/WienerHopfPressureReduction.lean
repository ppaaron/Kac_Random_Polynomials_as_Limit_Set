import KacLimitSet2611.WienerHopfLogMoments
import KacLimitSet2611.WienerHopfSymbolApproximation

/-! The remaining deterministic pressure problem is reduced to the actual
large-window closed-chain moment limits. Those limits are explicit hypotheses
here; this module does not assert them for higher powers. -/

open Filter Finset Polynomial
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_whWindowPowerMoment_zero_normalized :
    Tendsto (fun L : ℝ => whWindowPowerMoment L 0/L) atTop (𝓝 (whSpectralMoment 0)) := by
  rw [whSpectralMoment_zero]
  have he : (fun L : ℝ => whWindowPowerMoment L 0/L) =ᶠ[atTop] fun _ => 1/Real.pi := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [whWindowPowerMoment_zero L hL.le]
    field_simp
  exact (tendsto_congr' he).mpr tendsto_const_nhds

theorem tendsto_whNormalizedMomentPolynomial (p : ℝ[X])
    (hmom : ∀ n : ℕ, Tendsto (fun L : ℝ => whWindowPowerMoment L n/L) atTop
      (𝓝 (whSpectralMoment n))) :
    Tendsto (fun L : ℝ => whMomentPolynomial L p/L) atTop (𝓝 (whSymbolMomentPolynomial p)) := by
  simp only [whMomentPolynomial, sum_div, mul_div_assoc, whSymbolMomentPolynomial]
  apply tendsto_finset_sum
  intro n _
  exact (hmom n).const_mul _

theorem whLogDet_pressure_of_moment_limits (q : ℝ) (hq : -1 < q)
    (hmom : ∀ n : ℕ, Tendsto (fun L : ℝ => whWindowPowerMoment L n/L) atTop
      (𝓝 (whSpectralMoment n))) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L q)/L) atTop
      (𝓝 (whSymbolLogIntegral q)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε : ℝ := δ*Real.pi/3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_log_weighted_approx q hq ε hε
  have ht := tendsto_whNormalizedMomentPolynomial p hmom
  have hs := whSymbolLog_polynomial_error q ε hq p hp
  have he : ε/Real.pi = δ/3 := by dsimp [ε]; field_simp
  rw [he] at hs
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp ht (δ/3) (by positivity)] with L hL hpoly
  rw [Real.dist_eq] at hpoly ⊢
  have hd := whNormalizedLogDet_polynomial_error L q ε hL hq hε.le p hp
  rw [he] at hd
  have hs' : |whSymbolMomentPolynomial p-whSymbolLogIntegral q| ≤ δ/3 := by
    simpa only [abs_sub_comm] using hs
  have h1 := abs_sub_le (Real.log (whFredholmKernelSeries L q)/L)
    (whMomentPolynomial L p/L) (whSymbolLogIntegral q)
  have h2 := abs_sub_le (whMomentPolynomial L p/L)
    (whSymbolMomentPolynomial p) (whSymbolLogIntegral q)
  linarith

theorem whLogDet_pressure_tilt_of_moment_limits (θ : ℝ)
    (hmom : ∀ n : ℕ, Tendsto (fun L : ℝ => whWindowPowerMoment L n/L) atTop
      (𝓝 (whSpectralMoment n))) :
    Tendsto (fun L : ℝ => Real.log (whFredholmKernelSeries L (Real.exp (2*θ)-1))/L)
      atTop (𝓝 (2*kacPressure θ)) := by
  have hq : -1 < Real.exp (2*θ)-1 := by linarith [Real.exp_pos (2*θ)]
  simpa only [whSymbolLogIntegral_tilt] using
    whLogDet_pressure_of_moment_limits (Real.exp (2*θ)-1) hq hmom

end KacLimitSet2611
