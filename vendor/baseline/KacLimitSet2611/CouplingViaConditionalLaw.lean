import Mathlib.Probability.Kernel.CondDistrib

/-! Attach an original vector to an already sampled value of a measurable statistic. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem map_compProd_comap_graph {A B Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    (μ : Measure A) [SFinite μ] (κ : Kernel B Ω) [IsMarkovKernel κ]
    {Q : A → B} (hQ : Measurable Q) :
    (μ ⊗ₘ κ.comap Q hQ).map (fun p => (Q p.1,p.2)) = (μ.map Q) ⊗ₘ κ := by
  ext s hs
  have hM : Measurable (fun p : A × Ω => (Q p.1,p.2)) :=
    (hQ.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hM hs,Measure.compProd_apply (hM hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hQ]
  congr 1

theorem exists_sample_with_statistic
    {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    [MeasurableSingletonClass B] [MeasurableEq B] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Q : A → B} {T : Ω → B} (hQ : Measurable Q) (hT : Measurable T)
    (hLaw : ν.map Q = μ.map T) :
    ∃ m : Measure (A × Ω), IsProbabilityMeasure m ∧
      m.map Prod.fst = ν ∧ m.map Prod.snd = μ ∧
      ∀ᵐ p ∂m, Q p.1 = T p.2 := by
  let κ := condDistrib id T μ
  let m := ν ⊗ₘ κ.comap Q hQ
  have hgraph : m.map (fun p => (Q p.1,p.2)) = μ.map (fun ω => (T ω,ω)) := by
    change (ν ⊗ₘ κ.comap Q hQ).map (fun p => (Q p.1,p.2)) = _
    rw [map_compProd_comap_graph ν κ hQ,hLaw,
      compProd_map_condDistrib (Y:=id) measurable_id.aemeasurable]
    rfl
  have hM : Measurable (fun p : A × Ω => (Q p.1,p.2)) :=
    (hQ.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable (fun ω : Ω => (T ω,ω)) := hT.prodMk measurable_id
  have hsnd : m.map Prod.snd = μ := by
    have h := congrArg (fun μ' : Measure (B × Ω) => μ'.map Prod.snd) hgraph
    change (m.map _).map Prod.snd = (μ.map _).map Prod.snd at h
    simpa only [Measure.map_map measurable_snd hM,Measure.map_map measurable_snd hG,
      Function.comp_def,Measure.map_id'] using h
  refine ⟨m,inferInstance,Measure.fst_compProd _ _,hsnd,?_⟩
  have he : MeasurableSet { p : B × Ω | p.1 ≠ T p.2 } :=
    (measurableSet_eq_fun measurable_fst (hT.comp measurable_snd)).compl
  have hz := congrArg (fun μ' : Measure (B × Ω) => μ' { p | p.1 ≠ T p.2 }) hgraph
  change (m.map _ _) = (μ.map _ _) at hz
  rw [Measure.map_apply hM he,Measure.map_apply hG he] at hz
  rw [ae_iff]
  refine hz.trans ?_
  have hE : (fun ω => (T ω,ω)) ⁻¹' {p : B × Ω | p.1 ≠ T p.2} = ∅ := by ext ω; simp
  rw [hE,measure_empty]

end KacLimitSet2611

