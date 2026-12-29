import KacLimitSet2611.GaussianJointSignChange

/-! The density-slice intensity is measurable on the whole coordinate space. -/

open MeasureTheory Set Matrix
open scoped ENNReal

namespace KacLimitSet2611

theorem measurableSet_injective_real_tuple {ι : Type*} [Countable ι] :
    MeasurableSet {u : ι → ℝ | Function.Injective u} := by
  classical
  have he : {u : ι → ℝ | Function.Injective u} =
      ⋂ i : ι, ⋂ j : ι, {u : ι → ℝ | i ≠ j → u i ≠ u j} := by
    ext u
    simp only [mem_setOf_eq, mem_iInter, Function.injective_iff_pairwise_ne]
    rfl
  rw [he]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, true_implies]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

theorem gaussianSignChangeIntensity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) : 0 ≤ gaussianSignChangeIntensity u :=
  ENNReal.toReal_nonneg

theorem gaussianSignChangeIntensity_eq_zero_of_not_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (hu : ¬ Function.Injective u) : gaussianSignChangeIntensity u = 0 := by
  have hd : (gaussianPathJetCovariance u).det = 0 := by
    by_contra hn
    have hlin := Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) hn
    apply hu
    intro i j h
    have he : gaussianJetL2 (Sum.map u u (Sum.inl i)) = gaussianJetL2 (Sum.map u u (Sum.inl j)) := by
      simp only [Sum.map_inl, h]
    exact Sum.inl_injective (hlin.injective he)
  simp [gaussianSignChangeIntensity, gaussianSignChangeIntegral, centeredGaussianPDF, hd]

theorem measurable_gaussianSignChangeIntensity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (gaussianSignChangeIntensity : (ι → ℝ) → ℝ) := by
  classical
  let S := {u : ι → ℝ | Function.Injective u}
  have hcon : ContinuousOn gaussianSignChangeIntensity S :=
    fun u hu => (continuousAt_gaussianSignChangeIntensity u hu).continuousWithinAt
  have hm := hcon.measurable_piecewise (g := fun _ => 0) continuousOn_const measurableSet_injective_real_tuple
  have he : S.piecewise gaussianSignChangeIntensity (fun _ => 0) = gaussianSignChangeIntensity := by
    funext u
    by_cases hu : u ∈ S
    · exact piecewise_eq_of_mem S _ _ hu
    · rw [piecewise_eq_of_notMem S _ _ hu, gaussianSignChangeIntensity_eq_zero_of_not_injective _ hu]
  rwa [he] at hm

end KacLimitSet2611
