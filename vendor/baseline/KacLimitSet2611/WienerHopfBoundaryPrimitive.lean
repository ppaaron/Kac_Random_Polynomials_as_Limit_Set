import KacLimitSet2611.WienerHopfFeatureEnergy

/-! The actual forcing H(x)=2 integral_0^x rho and its L2 realization.
The global bound 2 is deliberately sufficient for polynomial boundary control. -/

open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def whBoundaryPrimitive (x : ℝ) : ℝ :=
  2 * ∫ t in (0:ℝ)..x, whDensity t

theorem continuous_whBoundaryPrimitive : Continuous whBoundaryPrimitive :=
  continuous_const.mul (integrable_whDensity.continuous_primitive 0)

theorem whBoundaryPrimitive_zero : whBoundaryPrimitive 0 = 0 := by
  simp [whBoundaryPrimitive]

theorem whBoundaryPrimitive_eq_Icc (x : ℝ) (hx : 0 ≤ x) :
    whBoundaryPrimitive x = 2 * ∫ t in Icc (0:ℝ) x, whDensity t := by
  rw [whBoundaryPrimitive, intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]

theorem whBoundaryPrimitive_abs_le (x : ℝ) : |whBoundaryPrimitive x| ≤ 2 := by
  have hi := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := whDensity) (μ := volume) (a := (0:ℝ)) (b := x)
  have hg := setIntegral_le_integral (s := uIoc (0:ℝ) x) integrable_whDensity.norm
    (ae_of_all _ (fun t => norm_nonneg (whDensity t)))
  have he : (∫ t : ℝ, ‖whDensity t‖) = 1 := by
    simp only [Real.norm_eq_abs, abs_of_pos (whDensity_pos _), integral_whDensity]
  rw [he] at hg
  have hb : |∫ t in (0:ℝ)..x, whDensity t| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using hi.trans hg
  simpa only [whBoundaryPrimitive, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), mul_one]
    using mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)

theorem memLp_whBoundaryPrimitive (L : ℝ) :
    MemLp whBoundaryPrimitive 2 (whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  exact MemLp.of_bound continuous_whBoundaryPrimitive.aestronglyMeasurable 2
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using whBoundaryPrimitive_abs_le x))

noncomputable def whBoundaryInput (L : ℝ) : Lp ℝ 2 (whWindowMeasure L) :=
  (memLp_whBoundaryPrimitive L).toLp whBoundaryPrimitive

theorem whBoundaryInput_ae (L : ℝ) :
    whBoundaryInput L =ᵐ[whWindowMeasure L] whBoundaryPrimitive :=
  (memLp_whBoundaryPrimitive L).coeFn_toLp

theorem whBoundaryInput_norm_sq_le (L : ℝ) (hL : 0 ≤ L) :
    ‖whBoundaryInput L‖^2 ≤ 4*L := by
  letI := whWindowMeasure_finite L
  rw [← integral_sq_L2]
  have hi := integral_mono_ae (Lp.memLp (whBoundaryInput L)).integrable_sq
    (integrable_const (4:ℝ)) (by
      filter_upwards [whBoundaryInput_ae L] with x hx
      rw [hx]
      have hb := whBoundaryPrimitive_abs_le x
      nlinarith [sq_abs (whBoundaryPrimitive x),
        mul_self_le_mul_self (abs_nonneg (whBoundaryPrimitive x)) hb])
  simpa only [integral_const, smul_eq_mul, whWindowMeasure_real_univ L hL, mul_comm L] using hi

end KacLimitSet2611
