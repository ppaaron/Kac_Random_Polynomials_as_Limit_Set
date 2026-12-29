import KacChapterSeven.PairRotation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem preserving_left_inverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g) (he : Function.LeftInverse g f) :
    MeasurePreserving g ν μ := by
  refine ⟨hg,?_⟩
  rw [←hf.map_eq,Measure.map_map hg hf.measurable,he.id,Measure.map_id]

def parityPaths (g : Path) : Path × Path :=
  (fun i => g (2*i),fun i => g (2*i+1))

theorem parityPaths_law :
    MeasurePreserving parityPaths gaussianCoefficientMeasure
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) := by
  have h := measurePreserving_interleaveKacCoefficients (gaussianReal 0 1)
  rw [iidCoefficientMeasure_gaussian] at h
  refine preserving_left_inverse h (by unfold parityPaths; fun_prop) ?_
  intro p
  simp only [parityPaths,interleaveKacCoefficients_even,interleaveKacCoefficients_odd]

def rotatePaths (p : Path × Path) : Path × Path :=
  (fun i => (pairMix (p.1 i,p.2 i)).1,fun i => (pairMix (p.1 i,p.2 i)).2)

theorem rotatePaths_law :
    MeasurePreserving rotatePaths (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure)
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) := by
  let ν := gaussianReal 0 1
  let V := fun z : ℕ → ℝ × ℝ => (fun i => (z i).1,fun i => (z i).2)
  have hv : Measurable V := by unfold V; fun_prop
  have hm := parallel_law (fun _ => ν) (fun _ => ν)
  have he := preserving_left_inverse hm hv (fun _ => rfl)
  exact he.comp (parallel_map (fun _ => ν) (fun _ => ν) (fun _ => ν.prod ν)
    (f:=fun _ => pairMix) (fun _ => pairMix_law))

end KacChapterSeven
