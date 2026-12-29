import KacLimitSet2611.KacCoefficientNonconcentration

/-! Differences of independent copies are symmetric and retain a
uniform probability of having a nontrivial magnitude. -/
open MeasureTheory Set

namespace KacLimitSet2611

noncomputable def coefficientDifferenceMeasure (ν : Measure ℝ) : Measure ℝ :=
  (ν.prod ν).map (fun p : ℝ×ℝ => p.1-p.2)

theorem coefficientDifferenceMeasure_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (coefficientDifferenceMeasure ν) := by
  refine ⟨?_⟩
  unfold coefficientDifferenceMeasure
  rw [Measure.map_apply (measurable_fst.sub measurable_snd) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem coefficientDifferenceMeasure_map_neg (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (coefficientDifferenceMeasure ν).map (fun x : ℝ => -x)=coefficientDifferenceMeasure ν := by
  let f := fun p : ℝ×ℝ => p.1-p.2
  have hf : Measurable f := measurable_fst.sub measurable_snd
  have h : (fun x : ℝ => -x) ∘ f=f ∘ Prod.swap := by
    funext p
    simp only [f,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,neg_sub]
  unfold coefficientDifferenceMeasure
  change ((ν.prod ν).map f).map (fun x : ℝ => -x)=(ν.prod ν).map f
  have hn : Measurable (fun x : ℝ => -x) := measurable_id.neg
  rw [Measure.map_map hn hf,h,←Measure.map_map hf measurable_swap]
  exact congrArg (fun μ : Measure (ℝ×ℝ) => μ.map f) (Measure.measurePreserving_swap (μ:=ν) (ν:=ν)).map_eq

theorem coefficientDifferenceMeasure_abs_gt_of_interval_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {r p : ℝ} (hp : p≤1)
    (h : ∀ a : ℝ, ν.real (Icc (a-r) (a+r))≤1-p) :
    p ≤ (coefficientDifferenceMeasure ν).real {x | r < |x|} := by
  let f := fun z : ℝ×ℝ => z.1-z.2
  let A : Set ℝ := {x | |x|≤r}
  have hf : Measurable f := measurable_fst.sub measurable_snd
  have hA : MeasurableSet A :=
    measurableSet_le measurable_id.abs measurable_const
  have hprod : (ν.prod ν) (f ⁻¹' A) ≤ ENNReal.ofReal (1-p) := by
    rw [Measure.prod_apply (hA.preimage hf)]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (1-p) ∂ν := by
        apply lintegral_mono
        intro a
        have hsec : (fun b : ℝ => (a,b)) ⁻¹' (f ⁻¹' A)=Icc (a-r) (a+r) := by
          ext b
          change |a-b|≤r ↔ b∈Icc (a-r) (a+r)
          rw [abs_le]
          exact ⟨fun hb => ⟨by linarith only [hb.2],by linarith only [hb.1]⟩,
            fun hb => ⟨by linarith only [hb.2],by linarith only [hb.1]⟩⟩
        change ν ((fun b : ℝ => (a,b)) ⁻¹' (f ⁻¹' A)) ≤ ENNReal.ofReal (1-p)
        rw [hsec]
        have he := ENNReal.ofReal_le_ofReal (h a)
        simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using he
      _ = _ := by simp
  let μ := coefficientDifferenceMeasure ν
  letI : IsProbabilityMeasure μ := coefficientDifferenceMeasure_probability ν
  have hμ : μ.real A≤1-p := by
    change ((ν.prod ν).map f).real A≤_
    rw [measureReal_def,Measure.map_apply hf hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr hp))
  have hcomp : Aᶜ={x : ℝ | r < |x|} := by
    ext x
    change (¬ |x|≤r) ↔ r < |x|
    exact not_le
  rw [←hcomp,measureReal_compl hA,probReal_univ]
  linarith only [hμ]

end KacLimitSet2611
