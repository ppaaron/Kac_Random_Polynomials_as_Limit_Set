import KacLimitSet2611.BoundedKernelIterate
import KacLimitSet2611.WienerHopfIntegratedMinor

/-! Actual window kernel powers and their closed-chain integrals.
Finite-feature convergence is proved by dominated convergence at every positive order. -/

open MeasureTheory Filter Finset Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def whSectionDensity (N : ℕ) (x y : ℝ) : ℝ :=
  (1/Real.pi)*sechSection N x y

theorem continuous_whSectionDensity (N : ℕ) :
    Continuous (fun z : ℝ × ℝ => whSectionDensity N z.1 z.2) := by
  unfold whSectionDensity sechSection
  exact (continuous_finset_sum _ (fun n _ =>
    ((continuous_sechFeature n).comp continuous_fst).mul
      ((continuous_sechFeature n).comp continuous_snd))).const_mul _

theorem whSectionDensity_abs_le (N : ℕ) (x y : ℝ) : |whSectionDensity N x y| ≤ 1/Real.pi := by
  rw [whSectionDensity, abs_mul, abs_of_pos (show 0 < 1/Real.pi by positivity)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (sechSection_abs_le_one N x y)
    (show 0 ≤ 1/Real.pi by positivity)

theorem tendsto_whSectionDensity (x y : ℝ) :
    Tendsto (fun N => whSectionDensity N x y) atTop (𝓝 (whDensity (x-y))) :=
  (tendsto_sechSection x y).const_mul (1/Real.pi)

noncomputable def whPowerKernel (L : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  kernelIterate (whWindowMeasure L) (fun a b => whDensity (a-b)) n x y

noncomputable def whSectionPowerKernel (L : ℝ) (N n : ℕ) (x y : ℝ) : ℝ :=
  kernelIterate (whWindowMeasure L) (whSectionDensity N) n x y

noncomputable def whWindowPowerMoment (L : ℝ) (n : ℕ) : ℝ :=
  ∫ x, whPowerKernel L n x x ∂whWindowMeasure L

noncomputable def whSectionPowerMoment (L : ℝ) (N n : ℕ) : ℝ :=
  ∫ x, whSectionPowerKernel L N n x x ∂whWindowMeasure L

theorem continuous_whPowerKernel (L : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => whPowerKernel L n z.1 z.2) := by
  letI := whWindowMeasure_finite L
  apply continuous_kernelIterate _ _ (continuous_whDensity.comp (continuous_fst.sub continuous_snd))
    (1/Real.pi) (by positivity)
  intro x y
  rw [abs_of_pos (whDensity_pos _)]
  exact whDensity_le _

theorem continuous_whSectionPowerKernel (L : ℝ) (N n : ℕ) :
    Continuous (fun z : ℝ × ℝ => whSectionPowerKernel L N n z.1 z.2) := by
  letI := whWindowMeasure_finite L
  exact continuous_kernelIterate _ _ (continuous_whSectionDensity N) (1/Real.pi)
    (by positivity) (whSectionDensity_abs_le N) n

theorem whPowerKernel_abs_le (L : ℝ) (hL : 0 ≤ L) (n : ℕ) (x y : ℝ) :
    |whPowerKernel L n x y| ≤ (1/Real.pi)*(L/Real.pi)^n := by
  letI := whWindowMeasure_finite L
  have hh := kernelIterate_abs_le (whWindowMeasure L) (fun a b => whDensity (a-b))
    (1/Real.pi) (by positivity) (fun a b => by
      rw [abs_of_pos (whDensity_pos _)]; exact whDensity_le _) n x y
  rw [whWindowMeasure_real_univ L hL] at hh
  convert hh using 1; congr 1; ring

theorem whSectionPowerKernel_abs_le (L : ℝ) (hL : 0 ≤ L) (N n : ℕ) (x y : ℝ) :
    |whSectionPowerKernel L N n x y| ≤ (1/Real.pi)*(L/Real.pi)^n := by
  letI := whWindowMeasure_finite L
  have hh := kernelIterate_abs_le (whWindowMeasure L) (whSectionDensity N) (1/Real.pi)
    (by positivity) (whSectionDensity_abs_le N) n x y
  rw [whWindowMeasure_real_univ L hL] at hh
  convert hh using 1; congr 1; ring

theorem integrable_whPowerKernel_diagonal (L : ℝ) (n : ℕ) :
    Integrable (fun x => whPowerKernel L n x x) (whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  apply integrable_kernelIterate_diagonal _ _
    (continuous_whDensity.comp (continuous_fst.sub continuous_snd)) (1/Real.pi) (by positivity)
  intro x y
  rw [abs_of_pos (whDensity_pos _)]
  exact whDensity_le _

theorem integrable_whSectionPowerKernel_diagonal (L : ℝ) (N n : ℕ) :
    Integrable (fun x => whSectionPowerKernel L N n x x) (whWindowMeasure L) := by
  letI := whWindowMeasure_finite L
  exact integrable_kernelIterate_diagonal _ _ (continuous_whSectionDensity N) (1/Real.pi)
    (by positivity) (whSectionDensity_abs_le N) n

theorem tendsto_whSectionPowerKernel (L : ℝ) (n : ℕ) (x y : ℝ) :
    Tendsto (fun N => whSectionPowerKernel L N n x y) atTop (𝓝 (whPowerKernel L n x y)) := by
  letI := whWindowMeasure_finite L
  exact tendsto_kernelIterate _ _ _ continuous_whSectionDensity (1/Real.pi)
    (by positivity) whSectionDensity_abs_le tendsto_whSectionDensity n x y

theorem tendsto_whSectionPowerMoment (L : ℝ) (n : ℕ) :
    Tendsto (fun N => whSectionPowerMoment L N n) atTop (𝓝 (whWindowPowerMoment L n)) := by
  letI := whWindowMeasure_finite L
  exact tendsto_integral_kernelIterate_diagonal _ _ _ continuous_whSectionDensity (1/Real.pi)
    (by positivity) whSectionDensity_abs_le tendsto_whSectionDensity n

theorem whWindowPowerMoment_zero (L : ℝ) (hL : 0 ≤ L) : whWindowPowerMoment L 0 = L/Real.pi := by
  simp only [whWindowPowerMoment, whPowerKernel, kernelIterate_zero, sub_self, whDensity,
    Real.cosh_zero, inv_one, mul_one, integral_const, smul_eq_mul,
    whWindowMeasure_real_univ L hL]
  ring

end KacLimitSet2611
