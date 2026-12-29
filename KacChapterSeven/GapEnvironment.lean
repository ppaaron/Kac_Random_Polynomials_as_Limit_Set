import KacChapterSeven.GapSample

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

abbrev GapWorld := GapArray × MarkTable

def gapExperiment (m : Path) (R : ℕ → Measure GapSample) :=
  (Measure.infinitePi R).prod (tableLaw m)

def missGap (m b : Path) (L : ℝ) (P n k : ℕ) :=
  gapProjection m b k ⁻¹' signedMiss n (gapOffset L P n k) (gapSlope P n)

structure GapEnvironment (m b : Path) (L : ℝ) (P n : ℕ) (R : ℕ → Measure GapSample) : Prop where
  prob : ∀ k, IsProbabilityMeasure (R k)
  gaussian : ∀ k, MeasurePreserving Prod.fst (R k) gaussianCoefficientMeasure
  table : ∀ k, MeasurePreserving Prod.snd (R k) (tableLaw m)
  error : ∀ k, (R k).real (missGap m b L P n k) ≤ 12*((n:ℝ)+2)^(-6:ℝ)

theorem gap_environment {m b : Path} {L : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ R, GapEnvironment m b L P n R := by
  have hm := all_scales hp (by linarith)
  filter_upwards [gap_signed_coupling hp hL P] with n hn
  choose Q hQ he using hn
  choose R hR hg ht hs using fun k => gap_sample_lift hm k (hQ k)
  refine ⟨R,hR,hg,ht,?_⟩
  intro k
  rw [missGap,(hs k).measureReal_preimage (signedMiss_meas _ _ _).nullMeasurableSet]
  exact he k

variable {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}

theorem GapEnvironment.world (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i) :
    IsProbabilityMeasure (gapExperiment m R) := by
  letI := h.prob
  letI := table_probability hm
  unfold gapExperiment
  infer_instance

theorem GapEnvironment.references (h : GapEnvironment m b L P n R) :
    MeasurePreserving (fun z : GapArray => fun k => (z k).1) (Measure.infinitePi R)
      (Measure.infinitePi fun _ : ℕ => gaussianCoefficientMeasure) := by
  letI := h.prob
  exact infinite_row_map (f:=fun _ => Prod.fst) h.gaussian

theorem GapEnvironment.select (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i)
    (f : ℕ → ℕ) :
    MeasurePreserving (fun z : GapArray => fun j => (z (f j)).2 j) (Measure.infinitePi R)
      (tableLaw m) := by
  letI := h.prob
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  have hl := infinite_row_map (f:=fun _ => Prod.snd) (ν:=fun _ => tableLaw m) h.table
  exact (select_rows_law (markSpaceLaw m) f).comp hl

end KacChapterSeven
