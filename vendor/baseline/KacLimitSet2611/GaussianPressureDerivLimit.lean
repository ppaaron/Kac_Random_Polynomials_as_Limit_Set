import KacLimitSet2611.GaussianPositivePressure
import KacLimitSet2611.GaussianTiltCalculus
import Mathlib.Probability.Moments.MGFAnalytic

/-! Convergence of the finite-volume pressure derivatives at every
positive tilt follows by squeezing between two secant slopes. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem gaussianZeroCount_interior_integrableExpSet (L s : ℝ) :
    s ∈ interior (integrableExpSet (gaussianZeroCount L) gaussianCoefficientMeasure) := by
  have h : integrableExpSet (gaussianZeroCount L) gaussianCoefficientMeasure=univ :=
    eq_univ_of_forall (fun t => integrable_exp_gaussianZeroCount L t)
  simp [h]

noncomputable def gaussianFinitePressure (L s : ℝ) : ℝ :=
  cgf (gaussianZeroCount L) gaussianCoefficientMeasure s/L

theorem hasDerivAt_gaussianFinitePressure (L s : ℝ) :
    HasDerivAt (gaussianFinitePressure L)
      (deriv (cgf (gaussianZeroCount L) gaussianCoefficientMeasure) s/L) s := by
  have h := analyticAt_cgf (gaussianZeroCount_interior_integrableExpSet L s)
  exact h.differentiableAt.hasDerivAt.div_const L

theorem convexOn_gaussianFinitePressure {L : ℝ} (hL : 0<L) :
    ConvexOn ℝ univ (gaussianFinitePressure L) := by
  let F := cgf (gaussianZeroCount L) gaussianCoefficientMeasure
  have hA (s : ℝ) : AnalyticAt ℝ F s :=
    analyticAt_cgf (gaussianZeroCount_interior_integrableExpSet L s)
  have hcv : ConvexOn ℝ univ F := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact fun s _ => (hA s).differentiableAt.differentiableWithinAt
    · exact fun s _ => (hA s).deriv.differentiableAt.differentiableWithinAt
    · intro s _
      rw [←iteratedDeriv_eq_iterate]
      rw [iteratedDeriv_two_cgf_eq_integral (gaussianZeroCount_interior_integrableExpSet L s)]
      exact div_nonneg (integral_nonneg (fun _ => by positivity))
        (mgf_pos (integrable_exp_gaussianZeroCount L s)).le
  have he : gaussianFinitePressure L=L⁻¹ • F := by
    funext s
    change F s/L=L⁻¹*F s
    rw [div_eq_mul_inv,mul_comm]
  rw [he]
  exact hcv.smul (inv_nonneg.mpr hL.le)

theorem tendsto_deriv_gaussianFinitePressure {s : ℝ} (hs : 0<s) :
    Tendsto (fun L : ℝ => deriv (gaussianFinitePressure L) s) atTop (𝓝 (deriv kacPressure s)) := by
  let a := deriv kacPressure s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht,hts,hUpper,hLower⟩ :=
    exists_kacPressure_tilt_increment hs (a:=a) rfl (show 0<ε/2 by positivity)
  have h₀ := tendsto_gaussianZeroCount_cgf_positive s hs.le
  have hp := tendsto_gaussianZeroCount_cgf_positive (s+t) (by linarith only [hs,ht])
  have hn := tendsto_gaussianZeroCount_cgf_positive (s-t) (sub_nonneg.mpr hts.le)
  have hu₀ : (kacPressure (s+t)-kacPressure s)/t ≤ a+ε/2 :=
    (div_le_iff₀ ht).mpr (by linarith only [hUpper])
  have hu : (kacPressure (s+t)-kacPressure s)/t < a+ε :=
    hu₀.trans_lt (by linarith only [hε])
  have hl : a-ε < (kacPressure s-kacPressure (s-t))/t :=
    (show a-ε<a-ε/2 by linarith only [hε]).trans_le
      ((le_div_iff₀ ht).mpr (by linarith only [hLower]))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((hp.sub h₀).div_const t).eventually (eventually_lt_nhds hu),
    ((h₀.sub hn).div_const t).eventually (eventually_gt_nhds hl)] with L hL hU hLo
  let F := gaussianFinitePressure L
  have hcv := convexOn_gaussianFinitePressure hL
  have hd := (hasDerivAt_gaussianFinitePressure L s).differentiableAt
  have hLeft := hcv.slope_le_deriv (mem_univ (s-t)) (mem_univ s) (sub_lt_self _ ht) hd
  have hRight := hcv.deriv_le_slope (mem_univ s) (mem_univ (s+t)) (lt_add_of_pos_right _ ht) hd
  rw [slope_def_field,show s-(s-t)=t by ring] at hLeft
  rw [slope_def_field,show s+t-s=t by ring] at hRight
  have hlo : a-ε<deriv F s := hLo.trans_le hLeft
  have hhi : deriv F s<a+ε := hRight.trans_lt hU
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hlo],by linarith only [hhi]⟩

end KacLimitSet2611
