import KacLimitSet2611.GaussianCoefficientSpace

/-! Reindexing and independence for coordinate families in a Gaussian product. -/

open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

noncomputable def gaussianProductMeasure (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

theorem gaussianProductMeasure_probability (ι : Type*) : IsProbabilityMeasure (gaussianProductMeasure ι) := by
  unfold gaussianProductMeasure
  infer_instance

attribute [instance] gaussianProductMeasure_probability

def reindexCoefficients {ι α : Type*} (f : α → ι) (ω : ι → ℝ) : α → ℝ := fun j => ω (f j)

theorem measurable_reindexCoefficients {ι α : Type*} (f : α → ι) :
    Measurable (reindexCoefficients f) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (f j))

private theorem independent_gaussian_evaluations (ι : Type*) :
    iIndepFun (fun (j : ι) (ω : ι → ℝ) => ω j) (gaussianProductMeasure ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1)
    (X := fun _ : ι => (id : ℝ → ℝ)) (fun _ => measurable_id)

theorem gaussianProductMeasure_map_reindex {ι α : Type*} (f : α → ι) (hf : Function.Injective f) :
    (gaussianProductMeasure ι).map (reindexCoefficients f) = gaussianProductMeasure α := by
  have hi := (independent_gaussian_evaluations ι).precomp hf
  have hd (j : α) : (gaussianProductMeasure ι).map (fun ω => ω (f j)) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : ι => gaussianReal 0 1) (f j)
  have hh := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j : α => measurable_pi_apply (f j))).mp hi
  change (gaussianProductMeasure ι).map (reindexCoefficients f) =
    Measure.infinitePi (fun j : α => (gaussianProductMeasure ι).map (fun ω => ω (f j))) at hh
  rw [show (fun j : α => (gaussianProductMeasure ι).map (fun ω => ω (f j))) =
    (fun _ => gaussianReal 0 1) from funext hd] at hh
  exact hh

theorem indepFun_gaussianProduct_reindex_of_disjoint {ι α β : Type*}
    (f : α → ι) (g : β → ι) (hfg : Disjoint (range f) (range g)) :
    IndepFun (reindexCoefficients f) (reindexCoefficients g) (gaussianProductMeasure ι) := by
  let m (j : ι) : MeasurableSpace (ι → ℝ) :=
    MeasurableSpace.comap (fun ω => ω j) inferInstance
  have hm (j : ι) : m j ≤ (inferInstance : MeasurableSpace (ι → ℝ)) :=
    measurable_iff_comap_le.mp (measurable_pi_apply j)
  have hi := indep_iSup_of_disjoint hm (independent_gaussian_evaluations ι).iIndep hfg
  have hf : MeasurableSpace.comap (reindexCoefficients f) inferInstance ≤ ⨆ j ∈ range f, m j := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, reindexCoefficients]
    apply iSup_le
    intro a
    exact le_iSup_of_le (f a) (le_iSup_of_le (mem_range_self _) le_rfl)
  have hg : MeasurableSpace.comap (reindexCoefficients g) inferInstance ≤ ⨆ j ∈ range g, m j := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, reindexCoefficients]
    apply iSup_le
    intro b
    exact le_iSup_of_le (g b) (le_iSup_of_le (mem_range_self _) le_rfl)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi hf) hg

end KacLimitSet2611
