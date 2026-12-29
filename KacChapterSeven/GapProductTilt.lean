import KacChapterSeven.RotatedCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem gapTilt_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {G : α → ℝ} (hg : Measurable G) (θ : ℝ) :
    gapTilt (μ.prod ν) (fun z => G z.1) θ = (gapTilt μ G θ).prod ν := by
  unfold gapTilt Measure.tilted
  rw [prod_withDensity_left (by fun_prop),integral_fun_fst (fun z => Real.exp (θ*G z)),
    probReal_univ,one_smul]

def gapArrayTotal (L : ℝ) (n : ℕ) (z : GapArray) :=
  ∑ i ∈ gapLabels L n, gapReferenceCount L i.1 (gapReferences z i)

theorem rotated_total (L : ℝ) (n : ℕ) : gapTotal L n (rotatedCount L) =
    fun z => gapArrayTotal L n z.1 := by
  funext z
  simp only [gapTotal,Finset.sum_apply,rotatedCount,gapArrayTotal]

variable {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}

theorem GapEnvironment.shifted (h : GapEnvironment m b L P n R)
    (hm : ∀ i, 2 ≤ m i) (θ : ℝ) :
    gapTilt (gapExperiment m R) (gapTotal L n (rotatedCount L)) θ =
      (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ).prod (tableLaw m) := by
  letI := h.prob
  letI := table_probability hm
  rw [rotated_total]
  apply gapTilt_prod
  exact Finset.measurable_sum _ fun i _ => (gapReferenceCount_meas L _).comp
    ((measurable_pi_apply i).comp h.rotated.measurable)

theorem GapEnvironment.shifted_prob (h : GapEnvironment m b L P n R)
    (hm : ∀ i, 2 ≤ m i) (hL : 30 ≤ L) (θ : ℝ) :
    IsProbabilityMeasure (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ) := by
  letI := h.prob
  letI := table_probability hm
  letI := h.world hm
  have hi := (gap_exponential (h.gaps hm hL) n θ).2.1
  rw [rotated_total] at hi
  have hg : Measurable (gapArrayTotal L n) :=
    Finset.measurable_sum _ fun i _ => (gapReferenceCount_meas L _).comp
      ((measurable_pi_apply i).comp h.rotated.measurable)
  apply isProbabilityMeasure_tilted
  exact (measurePreserving_fst (ν:=tableLaw m) (μ:=Measure.infinitePi R)).integrable_comp
    (g:=fun z => Real.exp (θ*gapArrayTotal L n z)) (by fun_prop) |>.mp hi

end KacChapterSeven
