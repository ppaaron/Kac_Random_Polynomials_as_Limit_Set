import KacLimitSet2611.SumLawMomentBound

/-! The normalized sum of a finite independent product has the convolution law. -/
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measurePreserving_iidCoefficient_finRestrict
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (d : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ => fun i : Fin d => x i)
      (iidCoefficientMeasure ν) (Measure.infinitePi (fun _ : Fin d => ν)) := by
  let e : Fin d ≃ (range d : Finset ℕ) :=
    { toFun := fun i => ⟨i.val,mem_range.mpr i.isLt⟩
      invFun := fun i => ⟨i.val,mem_range.mp i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f := (range d).restrict (π:=fun _ : ℕ => ℝ)
  have hf : Measurable f := measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  have he : Measurable (fun x : (↥(range d) : Type) → ℝ => x ∘ e) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val),?_⟩
  change (iidCoefficientMeasure ν).map ((fun x : (↥(range d) : Type) → ℝ => x ∘ e) ∘ f) = _
  rw [← Measure.map_map he hf]
  unfold iidCoefficientMeasure
  rw [Measure.infinitePi_map_restrict]
  repeat rw [Measure.infinitePi_eq_pi]
  have hm := (measurePreserving_piCongrLeft (fun _ : Fin d => ν) e.symm).map_eq
  have hE : (fun x : (↥(range d) : Type) → ℝ => x ∘ e) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e.symm) := by
    funext x i
    have he := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : Fin d => ℝ) x (e i)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he.symm
  rwa [hE]

noncomputable def normalizedFiniteBlockSum {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ i,x i)/Real.sqrt (d:ℝ)

theorem measurable_normalizedFiniteBlockSum (d : ℕ) :
    Measurable (@normalizedFiniteBlockSum d) :=
  (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).div_const _

theorem map_normalizedFiniteBlockSum (ν : Measure ℝ) [IsProbabilityMeasure ν] (d : ℕ) :
    (Measure.infinitePi (fun _ : Fin d => ν)).map normalizedFiniteBlockSum =
      normalizedConvolutionLaw ν d := by
  have h := measurePreserving_iidCoefficient_finRestrict ν d
  rw [← h.map_eq,Measure.map_map (measurable_normalizedFiniteBlockSum d) h.measurable]
  have he : normalizedFiniteBlockSum ∘ (fun x : ℕ → ℝ => fun i : Fin d => x i) =
      ((fun z : ℝ => z / Real.sqrt (d:ℝ)) ∘ (fun x : ℕ → ℝ => ∑ i ∈ range d,x i)) := by
    funext x
    simp only [Function.comp_apply,normalizedFiniteBlockSum,Fin.sum_univ_eq_sum_range]
  have hm : Measurable (fun z : ℝ => z / Real.sqrt (d:ℝ)) := by fun_prop
  rw [he,← Measure.map_map hm (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))]
  have hS := map_sum_range_eq_realConvolutionPower (fun i (x : ℕ → ℝ) => x i)
    (fun i => measurable_pi_apply i) (iidCoefficient_independent ν)
    (fun i => (iidCoefficient_hasLaw ν i).map_eq) d
  rw [hS]
  rfl

end KacLimitSet2611

