import KacLimitSet2611.ExponentialCoefficientLaw
import KacLimitSet2611.GaussianProductCoordinates

/-! Splitting an independent coefficient family along two disjoint groups
of indices preserves the product law. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem measurePreserving_iidCoefficientReindex {ι : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℕ → ι) (hf : Function.Injective f) :
    MeasurePreserving (reindexCoefficients f) (Measure.infinitePi (fun _ : ι => ν))
      (iidCoefficientMeasure ν) := by
  let P := Measure.infinitePi (fun _ : ι => ν)
  have hI : iIndepFun (fun (j : ι) (ξ : ι → ℝ) => ξ j) P :=
    iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ : ι => (id : ℝ → ℝ))
      (fun _ => measurable_id)
  apply measurePreserving_iidCoefficientPaths _ (fun j => measurable_pi_apply (f j)) (hI.precomp hf)
  intro j
  exact Measure.infinitePi_map_eval (fun _ : ι => ν) (f j)

theorem indepFun_iidCoefficientReindex_of_disjoint {ι : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f g : ℕ → ι) (hfg : Disjoint (range f) (range g)) :
    IndepFun (reindexCoefficients f) (reindexCoefficients g) (Measure.infinitePi (fun _ : ι => ν)) := by
  let P := Measure.infinitePi (fun _ : ι => ν)
  have hI : iIndepFun (fun (j : ι) (ξ : ι → ℝ) => ξ j) P :=
    iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ : ι => (id : ℝ → ℝ))
      (fun _ => measurable_id)
  let M (j : ι) : MeasurableSpace (ι → ℝ) := MeasurableSpace.comap (fun ξ => ξ j) inferInstance
  have hm (j : ι) : M j ≤ (inferInstance : MeasurableSpace (ι → ℝ)) :=
    measurable_iff_comap_le.mp (measurable_pi_apply j)
  have hi := indep_iSup_of_disjoint hm hI.iIndep hfg
  have hsub (u : ℕ → ι) : MeasurableSpace.comap (reindexCoefficients u) inferInstance ≤
      ⨆ j ∈ range u, M j := by
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,
      Function.comp_def,reindexCoefficients]
    exact iSup_le (fun j => le_iSup_of_le (u j) (le_iSup_of_le (mem_range_self _) le_rfl))
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi (hsub f)) (hsub g)

def iidCoefficientSplitEquiv {ι : Type*} (e : ℕ ⊕ ℕ ≃ ι) :
    (ι → ℝ) ≃ᵐ (ℕ → ℝ) × (ℕ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ℕ ⊕ ℕ => ℝ))

theorem measurePreserving_iidCoefficientSplit {ι : Type*} (e : ℕ ⊕ ℕ ≃ ι)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (iidCoefficientSplitEquiv e) (Measure.infinitePi (fun _ : ι => ν))
      ((iidCoefficientMeasure ν).prod (iidCoefficientMeasure ν)) := by
  let f (j : ℕ) := e (Sum.inl j)
  let g (j : ℕ) := e (Sum.inr j)
  have hd : Disjoint (range f) (range g) := by
    rw [Set.disjoint_left]
    rintro x ⟨i,rfl⟩ ⟨j,hj⟩
    exact Sum.inr_ne_inl (e.injective hj)
  have h₁ := measurePreserving_iidCoefficientReindex ν f (e.injective.comp Sum.inl_injective)
  have h₂ := measurePreserving_iidCoefficientReindex ν g (e.injective.comp Sum.inr_injective)
  have h := (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).mp
    (indepFun_iidCoefficientReindex_of_disjoint ν f g hd)
  rw [h₁.map_eq,h₂.map_eq] at h
  exact ⟨(iidCoefficientSplitEquiv e).measurable,h⟩

end KacLimitSet2611
