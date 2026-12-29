import KacChapterSeven.AmplitudeChoice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev ArraySpace := ℕ → LayerSpace
def sampleLaw (h L : Path) : Measure ArraySpace :=
  Measure.infinitePi fun _ => layerSpaceLaw h L

def stagePath (s : ℕ) (w : ArraySpace) : Path := fun j => stageValue s (w j)

def finalValue (w : LayerSpace) : ℝ := w.1 + sparseSum w.2

variable {h L : Path} (hp : SparseParameters h L)
include hp

theorem sample_probability : IsProbabilityMeasure (sampleLaw h L) := by
  letI := layerSpace_probability hp
  unfold sampleLaw
  infer_instance

theorem sample_eval (j : ℕ) :
    MeasurePreserving (fun w : ArraySpace => w j) (sampleLaw h L) (layerSpaceLaw h L) := by
  letI := layerSpace_probability hp
  exact measurePreserving_eval_infinitePi (fun _ => layerSpaceLaw h L) j

theorem sample_coord (j i : ℕ) :
    MeasurePreserving (fun w : ArraySpace => (w j).2 i)
      (sampleLaw h L) (layerLaw (h i) (L i)) := by
  letI := product_probability hp
  exact (sparse_eval hp i).comp ((measurePreserving_snd (μ := gaussianReal 0 1)).comp (sample_eval hp j))

theorem stage_preserving (s : ℕ) :
    MeasurePreserving (stagePath s) (sampleLaw h L) (iidCoefficientMeasure (stageLaw h L s)) := by
  letI := layerSpace_probability hp
  exact ⟨measurable_pi_lambda _ fun j => (measurable_stage s).comp (measurable_pi_apply j),
    Measure.infinitePi_map_pi _ (f := fun _ => stageValue s) (fun _ => measurable_stage s)⟩

theorem final_meas : AEMeasurable finalValue (layerSpaceLaw h L) := by
  letI := product_probability hp
  exact measurable_fst.aemeasurable.add ((sparse_sum_meas hp).comp_quasiMeasurePreserving
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := sparseProduct h L)).quasiMeasurePreserving)

def finalPath (w : ArraySpace) : Path := fun j => (final_meas hp).mk finalValue (w j)

theorem final_preserving :
    MeasurePreserving (finalPath hp) (sampleLaw h L) (iidCoefficientMeasure (sparseLaw h L)) := by
  letI := layerSpace_probability hp
  have hm := (final_meas hp).measurable_mk
  refine ⟨measurable_pi_lambda _ fun j => hm.comp (measurable_pi_apply j),?_⟩
  unfold finalPath sampleLaw
  rw [Measure.infinitePi_map_pi _ (f := fun _ => (final_meas hp).mk finalValue) (fun _ => hm)]
  simp_rw [← Measure.map_congr (final_meas hp).ae_eq_mk]
  rfl

theorem final_path_eq :
    ∀ᵐ w ∂sampleLaw h L, ∀ j, finalPath hp w j = finalValue (w j) := by
  apply ae_all_iff.mpr
  intro j
  exact (sample_eval hp j).quasiMeasurePreserving.ae (final_meas hp).ae_eq_mk.symm

theorem early_mark_bound (b s : ℕ) :
    (sampleLaw h L).real {w | ∃ j ≤ b, (w j).2 s ≠ 0} ≤ ((b:ℝ)+1) * (h s / L s^2) := by
  letI := sample_probability hp
  let E := fun j => {w : ArraySpace | (w j).2 s ≠ 0}
  have he (j : ℕ) : (sampleLaw h L).real (E j) = h s / L s^2 := by
    have hm : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0:ℝ)).compl
    exact ((sample_coord hp j s).measureReal_preimage hm.nullMeasurableSet).trans
      (layer_nonzero (step_h hp s) (step_L hp s))
  have heq : {w : ArraySpace | ∃ j ≤ b, (w j).2 s ≠ 0} =
      ⋃ j ∈ Finset.range (b+1), E j := by
    ext w
    simp [E]
  rw [heq]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simp [he]

omit hp in
theorem schedule_agreement {m : ℕ → ℕ} {A : Test} (hs : MeetsSchedule h L m A) :
    ∀ᵐ w ∂sampleLaw h L, ∀ᶠ s in atTop, ∀ j ≤ m (s+1),
      finalPath hs.1 w j = stagePath s w j := by
  letI := sample_probability hs.1
  let E := fun s => {w : ArraySpace | ∃ j ≤ m (s+1), (w j).2 s ≠ 0}
  have he : Summable fun s => (sampleLaw h L).real (E s) :=
    budget_summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun s => (early_mark_bound hs.1 _ s).trans (hs.2.2 s).1)
  filter_upwards [final_path_eq hs.1, ae_eventually_notMem_of_summable_measureReal he] with w hw hw'
  obtain ⟨a,ha⟩ := eventually_atTop.mp hw'
  filter_upwards [eventually_ge_atTop a] with s hs'
  intro j hj
  rw [hw j, finalValue, sparseSum, stagePath, stageValue, partialLayers]
  congr 1
  apply tsum_eq_sum
  intro t ht
  have hst : s ≤ t := by simpa only [Finset.mem_range, not_lt] using ht
  by_contra hne
  exact ha t (hs'.trans hst) ⟨j, hj.trans (hs.2.1.monotone (Nat.succ_le_succ hst)),hne⟩

end KacChapterSeven
