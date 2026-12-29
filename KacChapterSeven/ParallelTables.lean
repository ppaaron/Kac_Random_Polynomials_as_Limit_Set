import KacChapterSeven.GridTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem parallel_law {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ℕ → Measure α) (ν : ℕ → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (ℕ → α) × (ℕ → β) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
  let f := fun p : (ℕ → α) × (ℕ → β) => fun i => (p.1 i,p.2 i)
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨hf,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let g (i : ℕ) (a : α) := ν i (Prod.mk a ⁻¹' t i)
  have hg (i : ℕ) : Measurable (g i) := measurable_measure_prodMk_left (ht i)
  let X (i : ℕ) (a : ℕ → α) := g i (a i)
  have hX (i : ℕ) : Measurable (X i) := (hg i).comp (measurable_pi_apply i)
  have hi : iIndepFun X (Measure.infinitePi μ) := iIndepFun_infinitePi (P:=μ) (X:=g) hg
  have hs := MeasurableSet.pi s.countable_toSet (t:=t) (fun i _ => ht i)
  rw [Measure.map_apply hf hs,Measure.prod_apply (hs.preimage hf)]
  have he (x : ℕ → α) :
      Measure.infinitePi ν (Prod.mk x ⁻¹' (f ⁻¹' (s:Set ℕ).pi t)) = ∏ i ∈ s, X i x :=
    Measure.infinitePi_pi ν (t:=fun i => Prod.mk (x i) ⁻¹' t i) (fun i _ =>
      (ht i).preimage (measurable_const.prodMk measurable_id))
  simp_rw [he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi hX]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [Measure.prod_apply (ht i)]
  exact (measurePreserving_eval_infinitePi μ i).lintegral_comp (hg i)

theorem parallel_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : ℕ → Measure α) (ν : ℕ → Measure β) (ρ : ℕ → Measure γ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {f : ℕ → α × β → γ} (hf : ∀ i, MeasurePreserving (f i) ((μ i).prod (ν i)) (ρ i)) :
    MeasurePreserving (fun p : (ℕ → α) × (ℕ → β) => fun i => f i (p.1 i,p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (Measure.infinitePi ρ) := by
  suffices MeasurePreserving (fun a : ℕ → α × β => fun i => f i (a i))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) (Measure.infinitePi ρ) from
    this.comp (parallel_law μ ν)
  refine ⟨measurable_pi_lambda _ (fun i => (hf i).measurable.comp (measurable_pi_apply i)),?_⟩
  have h := Measure.infinitePi_map_pi (fun i => (μ i).prod (ν i)) (f:=f)
    (fun i => (hf i).measurable)
  simp_rw [(fun i => (hf i).map_eq)] at h
  exact h

end KacChapterSeven
