import KacChapterSeven.ConditionalWindow
import KacFiniteMomentLimitSet.PairedProductLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem iid_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} (h : MeasurePreserving f μ ν) :
    MeasurePreserving (fun x : ℕ → X => fun i => f (x i))
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => ν)) := by
  refine ⟨measurable_pi_lambda _ (fun i => h.measurable.comp (measurable_pi_apply i)),?_⟩
  rw [Measure.infinitePi_map_pi _ (fun _ => h.measurable)]
  simp_rw [h.map_eq]

theorem pair_mark_paths (ν : Measure ℝ) [IsProbabilityMeasure ν] (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : Path × (ℕ → ℝ × ℝ) => fun i => (z.1 i,z.2 i))
      ((iidCoefficientMeasure ν).prod (Measure.infinitePi (fun _ : ℕ => ρ)))
      (Measure.infinitePi (fun _ : ℕ => ν.prod ρ)) := by
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real (ℝ × ℝ)
  obtain ⟨g,hg,he⟩ := hf.exists_measurable_extend measurable_id (fun _ => inferInstance)
  letI := Measure.isProbabilityMeasure_map (μ:=ρ) hf.measurable.aemeasurable
  have hp : MeasurePreserving f ρ (ρ.map f) := ⟨hf.measurable,rfl⟩
  have hq : MeasurePreserving g (ρ.map f) ρ :=
    ⟨hg,by rw [Measure.map_map hg hf.measurable,he,Measure.map_id]⟩
  have h := (iid_preserving ((MeasurePreserving.id ν).prod hq)).comp
    ((measurePreserving_pair_product_paths ν (ρ.map f)).comp
      ((MeasurePreserving.id (iidCoefficientMeasure ν)).prod (iid_preserving hp)))
  convert h using 1
  funext z i
  exact Prod.ext rfl (congrFun he (z.2 i)).symm

def restoreCoord (w m : ℝ) (z : ℝ × ℝ × ℝ) := restoreOne w m z.1 z.2.1 z.2.2

theorem restoreCoord_meas (w m : ℝ) : Measurable (restoreCoord w m) := by
  unfold restoreCoord restoreOne markAmplitude
  exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) (by fun_prop)).sub_const _

def simulated (w m : ℝ) (ν : Measure ℝ) :=
  (ν.prod (markExp.prod markCoin)).map (restoreCoord w m)

instance simulated_prob (w m : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (simulated w m ν) :=
  Measure.isProbabilityMeasure_map (restoreCoord_meas w m).aemeasurable

theorem simulated_paths (w m : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : Path × (Path × Path) => restored w m z.1 z.2)
      ((iidCoefficientMeasure ν).prod restorations) (iidCoefficientMeasure (simulated w m ν)) := by
  have hr : MeasurePreserving (restoreCoord w m) (ν.prod (markExp.prod markCoin))
      (simulated w m ν) := ⟨restoreCoord_meas w m,rfl⟩
  exact (iid_preserving hr).comp ((pair_mark_paths ν _).comp
    ((MeasurePreserving.id (iidCoefficientMeasure ν)).prod
      (measurePreserving_pair_product_paths markExp markCoin)))

end KacChapterSeven
