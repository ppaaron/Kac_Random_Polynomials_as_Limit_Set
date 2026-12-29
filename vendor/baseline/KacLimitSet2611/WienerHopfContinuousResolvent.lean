import KacLimitSet2611.WienerHopfIntegral
import KacLimitSet2611.WienerHopfResolvent

/-! Continuous representatives of actual real resolvent solutions.
Endpoint values are defined through the integral equation, not through an
arbitrary representative of an L2 equivalence class. -/

open MeasureTheory Set

namespace KacLimitSet2611

theorem continuous_whKernelApply {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) : Continuous (whKernelApply μ f) := by
  apply continuous_of_dominated (bound := fun y => (1/Real.pi)*‖f y‖)
  · intro x
    exact (integrable_whKernelSection hf x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ (fun y => by
      rw [norm_mul, Real.norm_eq_abs (whDensity _), abs_of_pos (whDensity_pos _)]
      exact mul_le_mul_of_nonneg_right (whDensity_le _) (norm_nonneg _))
  · exact hf.norm.const_mul _
  · exact ae_of_all _ (fun y =>
      (continuous_whDensity.comp (continuous_id.sub continuous_const)).mul continuous_const)

theorem whKernelApply_congr_ae {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[μ] g) (x : ℝ) : whKernelApply μ f x = whKernelApply μ g x := by
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]

noncomputable def whResolventRepresentative (L q : ℝ) (hq : -1 < q)
    (H : ℝ → ℝ) (hH : MemLp H 2 (whWindowMeasure L)) (x : ℝ) : ℝ :=
  H x - q*whKernelApply (whWindowMeasure L) (whResolvent L q hq (hH.toLp H)) x

theorem continuous_whResolventRepresentative (L q : ℝ) (hq : -1 < q)
    (H : ℝ → ℝ) (hH : MemLp H 2 (whWindowMeasure L)) (hcont : Continuous H) :
    Continuous (whResolventRepresentative L q hq H hH) := by
  letI := whWindowMeasure_finite L
  exact hcont.sub (continuous_const.mul
    (continuous_whKernelApply ((Lp.memLp _).integrable (by norm_num))))

theorem whResolventRepresentative_ae (L q : ℝ) (hq : -1 < q)
    (H : ℝ → ℝ) (hH : MemLp H 2 (whWindowMeasure L)) :
    whResolventRepresentative L q hq H hH =ᵐ[whWindowMeasure L]
      whResolvent L q hq (hH.toLp H) := by
  let f := whResolvent L q hq (hH.toLp H)
  have hs : f + q • whOperator L f = hH.toLp H := whResolvent_solve L q hq _
  filter_upwards [Lp.coeFn_add f (q • whOperator L f), Lp.coeFn_smul q (whOperator L f),
    whOperator_ae_integral L f, hH.coeFn_toLp] with x hadd hsmul hop hinput
  have hx := congrArg (fun g : Lp ℝ 2 (whWindowMeasure L) => g x) hs
  dsimp only at hx
  rw [hadd] at hx
  change f x + (q • whOperator L f) x = (hH.toLp H) x at hx
  rw [hsmul, hinput] at hx
  change f x + q*(whOperator L f x) = H x at hx
  rw [hop] at hx
  change H x-q*(∫ y in Icc 0 L, whDensity (x-y)*f y) = f x
  linarith

theorem whResolventRepresentative_solve (L q : ℝ) (hq : -1 < q)
    (H : ℝ → ℝ) (hH : MemLp H 2 (whWindowMeasure L)) (x : ℝ) :
    whResolventRepresentative L q hq H hH x +
        q*whKernelApply (whWindowMeasure L) (whResolventRepresentative L q hq H hH) x =
      H x := by
  rw [whKernelApply_congr_ae (whResolventRepresentative_ae L q hq H hH) x]
  unfold whResolventRepresentative
  ring

theorem whResolventRepresentative_unique (L q : ℝ) (hL : 0 < L) (hq : -1 < q)
    (H : ℝ → ℝ) (hH : MemLp H 2 (whWindowMeasure L)) (hcont : Continuous H)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 L))
    (hgae : g =ᵐ[whWindowMeasure L] whResolvent L q hq (hH.toLp H)) :
    EqOn g (whResolventRepresentative L q hq H hH) (Icc 0 L) := by
  apply Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hL)
    (hgae.trans (whResolventRepresentative_ae L q hq H hH).symm) hg
    (continuous_whResolventRepresentative L q hq H hH hcont).continuousOn

end KacLimitSet2611
