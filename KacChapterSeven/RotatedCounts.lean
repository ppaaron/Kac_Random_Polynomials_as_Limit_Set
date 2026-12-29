import KacChapterSeven.GapReferences

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def gapReferenceCount (L : ℝ) (k : ℕ) (x : Path) : ℝ :=
  gaussianIntervalZeroCount (gapStart L k/2) (clusterTime L (k+1)/2) x

def rotatedCount (L : ℝ) (i : GapLabels) (z : GapWorld) :=
  gapReferenceCount L i.1 (gapReferences z.1 i)

theorem gapReferenceCount_meas (L : ℝ) (k : ℕ) : Measurable (gapReferenceCount L k) :=
  (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (measurable_gaussianIntervalZeroCount _ _)

theorem gapReferenceCount_law {L : ℝ} (hL : 30 ≤ L) (k : ℕ) :
    gaussianCoefficientMeasure.map (gapReferenceCount L k) =
      gaussianCoefficientMeasure.map (gaussianZeroCount (2*L*width k)) := by
  have hl : gapStart L k/2 < clusterTime L (k+1)/2 := by
    rw [gap_length]
    linarith only [mul_pos (show 0 < L by linarith) (width_pos k)]
  have he := gaussianIntervalZeroCount_map_eq_length hl
  rw [show clusterTime L (k+1)/2-gapStart L k/2 = 2*L*width k by rw [gap_length]; ring] at he
  have hm : Measurable (fun i : ℕ => (i:ℝ)) := measurable_of_countable _
  have ht := congrArg (Measure.map (fun i : ℕ => (i:ℝ))) he
  rw [Measure.map_map hm (measurable_gaussianIntervalZeroCount _ _),
    Measure.map_map hm (measurable_gaussianIntervalZeroCount _ _)] at ht
  exact ht

theorem GapEnvironment.gaps {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) (hL : 30 ≤ L) :
    GaussianGaps (gapExperiment m R) L (rotatedCount L) := by
  letI := h.prob
  letI := table_probability hm
  letI := h.world hm
  let X := fun (i : GapLabels) (z : GapWorld) => gapReferences z.1 i
  have he := h.rotated.comp (measurePreserving_fst (ν:=tableLaw m))
  have hx (i : GapLabels) : MeasurePreserving (X i) (gapExperiment m R) gaussianCoefficientMeasure :=
    (measurePreserving_eval_infinitePi (fun _ => gaussianCoefficientMeasure) i).comp he
  have hi : iIndepFun X (gapExperiment m R) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X:=X) (fun i => (hx i).measurable)]
    simp_rw [(fun i => (hx i).map_eq)]
    exact he.map_eq
  refine ⟨hi.comp (fun i => gapReferenceCount L i.1) (fun _ => gapReferenceCount_meas _ _),?_⟩
  intro i
  have hv := gapReferenceCount_meas L i.1
  have ht := hv.comp (hx i).measurable
  refine ⟨ht,ht.aemeasurable,(measurable_gaussianZeroCount _).aemeasurable,?_⟩
  change Measure.map (gapReferenceCount L i.1 ∘ X i) _ = _
  rw [←Measure.map_map hv (hx i).measurable,(hx i).map_eq,gapReferenceCount_law hL]

end KacChapterSeven
