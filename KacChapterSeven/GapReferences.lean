import KacChapterSeven.ParityLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def boolTable {α : Type*} (p : α × α) (s : Bool) := if s then p.1 else p.2

theorem boolTable_law {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : MeasurePreserving boolTable (μ.prod μ)
      (Measure.infinitePi fun _ : Bool => μ) := by
  have hm : Measurable (boolTable (α:=α)) :=
    measurable_pi_lambda _ (fun s => by
      cases s
      · exact measurable_snd
      · exact measurable_fst)
  refine ⟨hm,?_⟩
  rw [Measure.infinitePi_eq_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  have he : boolTable ⁻¹' Set.univ.pi s = s true ×ˢ s false := by
    ext z
    simp [boolTable,and_comm]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.prod_prod,Fintype.prod_bool]

def gapReferences (z : GapArray) (q : GapLabels) :=
  boolTable (rotatePaths (parityPaths (z q.1).1)) q.2

theorem GapEnvironment.rotated {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) :
    MeasurePreserving gapReferences (Measure.infinitePi R)
      (Measure.infinitePi fun _ : GapLabels => gaussianCoefficientMeasure) := by
  letI := h.prob
  let f := boolTable ∘ rotatePaths ∘ parityPaths ∘ (Prod.fst : GapSample → Path)
  have hf (k : ℕ) : MeasurePreserving f (R k)
      (Measure.infinitePi fun _ : Bool => gaussianCoefficientMeasure) :=
    (boolTable_law _).comp (rotatePaths_law.comp (parityPaths_law.comp (h.gaussian k)))
  let e := MeasurableEquiv.curry ℕ Bool Path
  have he : MeasurePreserving e (Measure.infinitePi fun _ : GapLabels => gaussianCoefficientMeasure)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Bool => gaussianCoefficientMeasure) :=
    ⟨e.measurable,Measure.infinitePi_map_curry (fun _ _ => gaussianCoefficientMeasure)⟩
  exact (MeasurePreserving.symm e he).comp (infinite_row_map (f:=fun _ => f) hf)

end KacChapterSeven
