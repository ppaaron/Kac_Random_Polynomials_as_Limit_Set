import KacFiniteMomentLimitSet.FilteredHighDerivativeKernel
import KacFiniteMomentLimitSet.CenteredAnalyticCircleEnvelope

set_option autoImplicit false

open MeasureTheory Complex Metric Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def filteredHighCircleEnvelope {Ω : Type*} (X : ℕ → Ω → ℝ)
    (E F D : Finset ℕ) (t : ℝ) (h q : ℕ) (ω : Ω) : ℝ :=
  centeredCoefficientCircleEnvelope (fun i : D => X i)
    (fun i : D => filteredHighDerivativeKernel E F t h q i)
    ((t + t / 2048 : ℝ) : ℂ) (t / 8) ω

theorem filteredHighCircleEnvelope_nonnegative {Ω : Type*} (X : ℕ → Ω → ℝ)
    (E F D : Finset ℕ) (t : ℝ) (h q : ℕ) (ω : Ω) : 0 ≤ filteredHighCircleEnvelope X E F D t h q ω :=
  centeredCoefficientCircleEnvelope_nonnegative _ _ _ _ _

theorem short_high_circle_re_lower {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ sphere ((t + t / 2048 : ℝ) : ℂ) |t / 8|) : 7 * t / 8 ≤ z.re := by
  have hNorm := mem_sphere_iff_norm.mp hz
  rw [abs_of_pos (div_pos ht (by norm_num))] at hNorm
  have hRe := (abs_le.mp (Complex.abs_re_le_norm (z - ((t + t / 2048 : ℝ) : ℂ)))).1
  rw [Complex.sub_re, Complex.ofReal_re, hNorm] at hRe
  linarith only [hRe, ht]

theorem filteredHighCircleEnvelope_dominates {Ω : Type*} (X : ℕ → Ω → ℝ)
    (E F D : Finset ℕ) {t : ℝ} (ht : 0 < t) (h q : ℕ) (ω : Ω) (z : ℂ)
    (hz : ‖z - ((t + t / 2048 : ℝ) : ℂ)‖ ≤ t / 16) :
    ‖∑ i : D, (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z‖ ≤
      filteredHighCircleEnvelope X E F D t h q ω := by
  let c : ℂ := ((t + t / 2048 : ℝ) : ℂ)
  let f (z : ℂ) := ∑ i : D, (X i ω : ℂ) * filteredHighDerivativeKernel E F t h q i z
  have hR : 0 < t / 8 := div_pos ht (by norm_num)
  have hAnalytic : AnalyticOnNhd ℂ f (closedBall c (t / 8)) := by
    intro z _
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun i _ => analyticAt_const.mul (filteredHighDerivativeKernel_analytic E F t h q i z (Set.mem_univ z)))
  have hDiff : DiffContOnCl ℂ f (ball c (t / 8)) := by
    apply DifferentiableOn.diffContOnCl
    simpa only [closure_ball c hR.ne'] using hAnalytic.differentiableOn
  exact analytic_half_disk_norm_le_circle_average hR hDiff
    (by simpa only [div_div, show (8 : ℝ) * 2 = 16 by norm_num, c] using hz)

theorem short_high_interval_in_half_circle {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Icc t (t + t / 1024)) :
    ‖(s : ℂ) - ((t + t / 2048 : ℝ) : ℂ)‖ ≤ t / 16 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith only [hs.1, hs.2, ht]

end KacFiniteMomentLimitSet
