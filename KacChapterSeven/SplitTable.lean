import KacChapterSeven.ParallelTables

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def splitEntry (r : ℕ) (p : MarkSpace × MarkSpace) : MarkSpace :=
  (p.1.1,fun i => if i < r then p.1.2 i else p.2.2 i)

def splitTable (m : Path) (p : MarkTable × MarkTable) (j : ℕ) :=
  splitEntry (localCut m j) (p.1 j,p.2 j)

theorem splitEntry_law {m : Path} (hm : ∀ i, 2 ≤ m i) (r : ℕ) :
    MeasurePreserving (splitEntry r) ((markSpaceLaw m).prod (markSpaceLaw m)) (markSpaceLaw m) := by
  letI := marks_prob hm
  letI := fun i => mark_prob (hm i)
  let μ := gaussianReal 0 1
  let f (i : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) := if i < r then p.1 else p.2
  have hf (i : ℕ) : MeasurePreserving (f i) ((markLaw (m i)).prod (markLaw (m i)))
      (markLaw (m i)) := by
    by_cases hi : i < r
    · simpa only [f,if_pos hi] using
        (measurePreserving_fst (μ:=markLaw (m i)) (ν:=markLaw (m i)))
    · simpa only [f,if_neg hi] using
        (measurePreserving_snd (μ:=markLaw (m i)) (ν:=markLaw (m i)))
  have hi := parallel_map _ _ _ hf
  have h₁ := (MeasurePreserving.id (μ.prod (marks m))).prod
    (measurePreserving_snd (μ:=μ) (ν:=marks m))
  have h₂ := measurePreserving_prodAssoc μ (marks m) (marks m)
  exact ((MeasurePreserving.id μ).prod hi).comp (h₂.comp h₁)

theorem splitTable_law {m : Path} (hm : ∀ i, 2 ≤ m i) :
    MeasurePreserving (splitTable m) ((tableLaw m).prod (tableLaw m)) (tableLaw m) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  exact parallel_map _ _ _ (fun j => splitEntry_law hm (localCut m j))

theorem splitTable_coefficients {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    MeasurePreserving (fun p => byDegree b (splitTable m p))
      ((tableLaw m).prod (tableLaw m)) (iidCoefficientMeasure (inwardLaw m b)) :=
  (byDegree_preserving hp hL).comp (splitTable_law (all_scales hp (by linarith)))

end KacChapterSeven
