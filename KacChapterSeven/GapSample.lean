import KacChapterSeven.SelectRows

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

abbrev GapSample := Path × MarkTable
abbrev GapArray := ℕ → GapSample

def gapRows (m b : Path) (k : ℕ) (w : MarkTable) : Path := fun j => gapVar m b k (w j)

theorem gapRows_law {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (k : ℕ) :
    MeasurePreserving (gapRows m b k) (tableLaw m) (iidCoefficientMeasure (gapLaw m b k)) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  exact infinite_row_map (μ:=fun _ => markSpaceLaw m)
    (f:=fun _ => gapVar m b k) (ν:=fun _ => gapLaw m b k)
    (fun _ => ⟨gapVar_meas _ _ _,rfl⟩)

def gapProjection (m b : Path) (k : ℕ) (p : GapSample) := (gapRows m b k p.2,p.1)

theorem gapProjection_meas {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) (k : ℕ) :
    Measurable (gapProjection m b k) :=
  ((gapRows_law hm b k).measurable.comp measurable_snd).prodMk measurable_fst

theorem gap_sample_lift {m b : Path} (hm : ∀ i, 2 ≤ m i) (k : ℕ)
    {Q} (hq : CoupledToGaussian (gapLaw m b k) Q) :
    ∃ R : Measure GapSample, IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R gaussianCoefficientMeasure ∧
      MeasurePreserving Prod.snd R (tableLaw m) ∧
      MeasurePreserving (gapProjection m b k) R Q := by
  letI : StandardBorelSpace MarkSpace := inferInstance
  letI := table_probability hm
  letI := hq.1
  have ht := gapRows_law hm b k
  obtain ⟨P,hP,h₁,h₂,he⟩ := exists_sample_with_statistic Q (tableLaw m) measurable_fst
    ht.measurable (hq.2.1.trans ht.map_eq.symm)
  letI := hP
  let J := fun z : (Path × Path) × MarkTable => (z.1.2,z.2)
  have hj : Measurable J := measurable_fst.snd.prodMk measurable_snd
  refine ⟨P.map J,Measure.isProbabilityMeasure_map hj.aemeasurable,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,⟨gapProjection_meas hm b k,?_⟩⟩
  · rw [Measure.map_map measurable_fst hj]
    change P.map (Prod.snd ∘ Prod.fst) = _
    rw [←Measure.map_map measurable_snd measurable_fst,h₁,hq.2.2]
  · rw [Measure.map_map measurable_snd hj]
    exact h₂
  · rw [Measure.map_map (gapProjection_meas hm b k) hj]
    apply Eq.trans _ h₁
    apply Measure.map_congr
    filter_upwards [he] with p hp
    exact Prod.ext hp.symm rfl

end KacChapterSeven
