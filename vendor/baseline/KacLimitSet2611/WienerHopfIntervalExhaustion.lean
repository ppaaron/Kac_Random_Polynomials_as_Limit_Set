import KacLimitSet2611.WienerHopfIntervalKernel

/-! Interval kernel iterates tend to whole-line convolutions whenever both
endpoints escape to the corresponding infinities. The proof uses an integrable
majorant independent of the interval and works at every positive power. -/

open MeasureTheory Set Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_whIntervalKernel_of_exhaustion
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a b : ι → ℝ) (ha : Tendsto a l atBot) (hb : Tendsto b l atTop)
    (n : ℕ) (x y : ℝ) :
    Tendsto (fun r => whIntervalKernel (a r) (b r) n x y) l
      (𝓝 (whConvolutionDensity n (x-y))) := by
  induction n generalizing x y with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
      let F : ι → ℝ → ℝ := fun r =>
        (Icc (a r) (b r)).indicator
          (fun t => whDensity (x-t)*whIntervalKernel (a r) (b r) n t y)
      have hmeas : ∀ᶠ r in l, AEStronglyMeasurable (F r) volume :=
        Eventually.of_forall (fun r =>
          (integrable_whIntervalKernel_step (a r) (b r) n x y).aestronglyMeasurable.indicator
            measurableSet_Icc)
      have hbound : ∀ᶠ r in l, ∀ᵐ t ∂volume, ‖F r t‖ ≤ whDensity (x-t)*(1/Real.pi) := by
        apply Eventually.of_forall
        intro r
        apply ae_of_all
        intro t
        by_cases ht : t ∈ Icc (a r) (b r)
        · simp only [F, indicator_of_mem ht, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (whDensity_pos _).le (whIntervalKernel_nonneg _ _ _ _ _))]
          exact mul_le_mul_of_nonneg_left (whIntervalKernel_le _ _ _ _ _) (whDensity_pos _).le
        · simp only [F, indicator_of_notMem ht, norm_zero]
          exact mul_nonneg (whDensity_pos _).le (by positivity)
      have hlim : ∀ᵐ t ∂volume, Tendsto (fun r => F r t) l
          (𝓝 (whDensity (x-t)*whConvolutionDensity n (t-y))) := by
        apply ae_of_all
        intro t
        apply ((ih t y).const_mul (whDensity (x-t))).congr'
        filter_upwards [ha.eventually (eventually_le_atBot t),
          hb.eventually (eventually_ge_atTop t)] with r har hbr
        simp only [F, indicator_of_mem (show t ∈ Icc (a r) (b r) from ⟨har,hbr⟩)]
      have hd := tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ => whDensity (x-t)*(1/Real.pi)) hmeas hbound
        ((integrable_whDensity.comp_sub_left x).mul_const (1/Real.pi)) hlim
      have he : (fun r => ∫ t, F r t) =
          fun r => whIntervalKernel (a r) (b r) (n+1) x y := by
        funext r
        exact integral_indicator measurableSet_Icc
      rw [he, whConvolutionDensity_succ_shifted] at hd
      exact hd

theorem tendsto_whIntervalKernel_centered (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1)
    (n : ℕ) :
    Tendsto (fun L : ℝ => whIntervalKernel (-L*u) (L*(1-u)) n 0 0) atTop
      (𝓝 (whConvolutionDensity n 0)) := by
  have ha : Tendsto (fun L : ℝ => -L*u) atTop atBot := by
    simpa only [neg_mul] using tendsto_neg_atTop_atBot.comp
      ((tendsto_mul_const_atTop_of_pos hu.1).mpr tendsto_id)
  have hb : Tendsto (fun L : ℝ => L*(1-u)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (sub_pos.mpr hu.2)).mpr tendsto_id
  simpa only [sub_self] using
    tendsto_whIntervalKernel_of_exhaustion _ _ ha hb n 0 0

end KacLimitSet2611
