import KacChapterSeven.LargeTest

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def changeOne {α β : Type} (i : ℕ) (f : α × β → α) (p : (ℕ → α) × β) (j : ℕ) :=
  if j = i then f (p.1 j,p.2) else p.1 j

theorem resample_one {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ℕ → Measure α) [∀ j, IsProbabilityMeasure (μ j)] {ν : Measure β}
    [IsProbabilityMeasure ν] {i : ℕ} {f : α × β → α}
    (hf : MeasurePreserving f ((μ i).prod ν) (μ i)) :
    MeasurePreserving (changeOne i f) ((Measure.infinitePi μ).prod ν) (Measure.infinitePi μ) := by
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  have he : MeasurePreserving (fun w : ℕ → β => w i) Q ν :=
    ⟨measurable_pi_apply i,Measure.infinitePi_map_eval _ _⟩
  have hp := (MeasurePreserving.id (Measure.infinitePi μ)).prod he
  let g (j : ℕ) : α × β → α := if j = i then f else Prod.fst
  have hg (j) : MeasurePreserving (g j) ((μ j).prod ν) (μ j) := by
    by_cases h : j = i
    · subst j; simpa [g] using hf
    simpa [g,h] using (measurePreserving_fst (μ:=μ j) (ν:=ν))
  have hu := parallel_map μ (fun _ => ν) μ hg
  refine ⟨measurable_pi_lambda _ (fun j => ?_),?_⟩
  · unfold changeOne
    split_ifs
    · exact hf.measurable.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
    exact (measurable_pi_apply j).comp measurable_fst
  rw [←hp.map_eq,Measure.map_map _ hp.measurable]
  · convert hu.map_eq using 2
    ext p j
    by_cases h : j = i <;> simp [g,changeOne,h]
  · apply measurable_pi_lambda
    intro j
    unfold changeOne
    split_ifs
    · exact hf.measurable.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
    exact (measurable_pi_apply j).comp measurable_fst

theorem resample_second {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ρ]
    {f : β × γ → β} (hf : MeasurePreserving f (ν.prod ρ) ν) :
    MeasurePreserving (fun p : (α × β) × γ => (p.1.1, f (p.1.2,p.2))) ((μ.prod ν).prod ρ)
      (μ.prod ν) :=
  ((MeasurePreserving.id μ).prod hf).comp (measurePreserving_prodAssoc _ _ _)

end KacChapterSeven
