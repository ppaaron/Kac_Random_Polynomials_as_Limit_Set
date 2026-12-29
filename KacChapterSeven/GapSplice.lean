import KacChapterSeven.CentralSegment

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

open scoped Classical in
def spliceRow (L H : ℝ) (n j : ℕ) (p : MarkSpace × MarkSpace) :=
  if ∃ k, centralSegment L H n k j then splitEntry (firstLayer (gapIndex L H n j + 1)) p else p.2

def gapSplice (L H : ℝ) (n : ℕ) (z : GapWorld) (j : ℕ) :=
  spliceRow L H n j ((z.1 (gapIndex L H n j)).2 j,z.2 j)

theorem spliceRow_law {m : Path} (hm : ∀ i, 2 ≤ m i) (L H : ℝ) (n j : ℕ) :
    MeasurePreserving (spliceRow L H n j) ((markSpaceLaw m).prod (markSpaceLaw m))
      (markSpaceLaw m) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  unfold spliceRow
  by_cases hs : ∃ k, centralSegment L H n k j
  · simp only [if_pos hs]
    exact splitEntry_law hm _
  · simp only [if_neg hs]
    exact measurePreserving_snd

variable {m b : Path} {L H : ℝ} {P n k j : ℕ} {R : ℕ → Measure GapSample}

theorem GapEnvironment.splice (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) (H : ℝ) :
    MeasurePreserving (gapSplice L H n) (gapExperiment m R) (tableLaw m) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  letI := h.prob
  letI := table_probability hm
  have hx := (h.select hm (gapIndex L H n)).prod (MeasurePreserving.id (tableLaw m))
  exact (parallel_map _ _ _ (fun i => spliceRow_law hm L H n i)).comp hx

theorem GapEnvironment.coefficients (h : GapEnvironment m b L P n R)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (H : ℝ) :
    MeasurePreserving (fun z => byDegree b (gapSplice L H n z)) (gapExperiment m R)
      (iidCoefficientMeasure (inwardLaw m b)) :=
  (byDegree_preserving hp hL).comp (h.splice (all_scales hp (by linarith)) H)

theorem splice_on (hL : 30 ≤ L) (hh : 0 < H) (hk : centralSegment L H n k j) (z : GapWorld) :
    gapSplice L H n z j = splitEntry (firstLayer (k+1)) ((z.1 k).2 j,z.2 j) := by
  simp only [gapSplice,spliceRow,if_pos (show ∃ k, centralSegment L H n k j from ⟨k,hk⟩),
    gapIndex_on hL hh hk]

theorem splice_off (hs : ¬∃ k, centralSegment L H n k j) (z : GapWorld) :
    gapSplice L H n z j = z.2 j := by simp only [gapSplice,spliceRow,if_neg hs]

end KacChapterSeven
