import KacChapterSeven.ResampleCoordinate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def freshAmplitude (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (p.1.1,p.2)

def freshRow (i : ℕ) (p : MarkSpace × ℝ) : MarkSpace :=
  (p.1.1,changeOne i freshAmplitude (p.1.2,p.2))

def freshPair (i : ℕ × ℕ) (z : GapWorld) (u : ℝ) : GapWorld :=
  (z.1,changeOne i.2 (freshRow i.1) (z.2,u))

theorem fresh_pair_preserving {m : Path} (hm : ∀ i, 2 ≤ m i)
    (P : Measure GapArray) [IsProbabilityMeasure P] (i : ℕ × ℕ) :
    MeasurePreserving (Function.uncurry (freshPair i))
      ((P.prod (tableLaw m)).prod intervalUniform) (P.prod (tableLaw m)) := by
  letI := uniform_prob
  letI := activation_prob (hm i.1)
  letI := fun j => mark_prob (hm j)
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  letI := table_probability hm
  have hf : MeasurePreserving freshAmplitude ((markLaw (m i.1)).prod intervalUniform)
      (markLaw (m i.1)) :=
    resample_second (μ:=activation (m i.1)) (ν:=intervalUniform) measurePreserving_snd
  have hr : MeasurePreserving (freshRow i.1) ((markSpaceLaw m).prod intervalUniform)
      (markSpaceLaw m) := resample_second (μ:=gaussianReal 0 1) (ν:=marks m)
        (resample_one (fun j => markLaw (m j)) (i:=i.1) hf)
  exact resample_second (μ:=P) (ν:=tableLaw m)
    (resample_one (fun _ => markSpaceLaw m) (i:=i.2) hr)

theorem fresh_pair_flag (i j : ℕ × ℕ) (z : GapWorld) (u : ℝ) :
    flagAt j (freshPair i z u).2 = flagAt j z.2 := by
  simp only [flagAt,tableEntry,freshPair,changeOne,freshRow]
  split_ifs
  · simp only [changeOne,freshAmplitude]; split_ifs <;> rfl
  rfl

theorem fresh_pair_base (i : ℕ × ℕ) (z : GapWorld) (u : ℝ) (j : ℕ) :
    ((freshPair i z u).2 j).1 = (z.2 j).1 := by
  simp only [freshPair,changeOne,freshRow]
  split_ifs <;> rfl

theorem fresh_pair_mark (i j : ℕ × ℕ) (z : GapWorld) (u : ℝ) :
    (tableEntry j (freshPair i z u).2).2 =
      if j = i then u else (tableEntry j z.2).2 := by
  simp only [tableEntry,freshPair,changeOne,freshRow,Prod.ext_iff]
  by_cases hh : j.2 = i.2
  · simp [hh,changeOne,freshAmplitude]; split_ifs <;> rfl
  simp [hh]

end KacChapterSeven
