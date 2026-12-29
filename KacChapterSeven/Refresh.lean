import KacChapterSeven.StageEvents
import KacLimitSet2611.IidCoefficientSplit

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def refreshIndex (i j : ℕ) : ℕ ⊕ ℕ := if j = i then Sum.inr i else Sum.inl j

theorem refreshIndex_injective (i : ℕ) : Function.Injective (refreshIndex i) := by
  intro j k h
  unfold refreshIndex at h
  split_ifs at h <;> simp_all

theorem refresh_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
    MeasurePreserving (fun p : Path × ℝ => Function.update p.1 i p.2)
      ((iidCoefficientMeasure ν).prod ν) (iidCoefficientMeasure ν) := by
  let μ := iidCoefficientMeasure ν
  let e := iidCoefficientSplitEquiv (Equiv.refl (ℕ ⊕ ℕ))
  have he := (measurePreserving_iidCoefficientSplit (Equiv.refl (ℕ ⊕ ℕ)) ν).symm
  have h := (measurePreserving_iidCoefficientReindex ν _ (refreshIndex_injective i)).comp he
  have hh : MeasurePreserving (fun p : Path × Path => Function.update p.1 i (p.2 i))
      (μ.prod μ) μ := by
    convert h using 1
    funext p j
    change Function.update p.1 i (p.2 i) j = e.symm p (refreshIndex i j)
    by_cases hj : j = i
    · subst j; rw [Function.update_self,refreshIndex,if_pos rfl]; rfl
    · rw [Function.update_of_ne hj,refreshIndex,if_neg hj]; rfl
  have hu : MeasurePreserving (Prod.map id (Function.eval i)) (μ.prod μ) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i)
  have hm : Measurable (fun p : Path × ℝ => Function.update p.1 i p.2) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j=i
    · subst j; simpa only [Function.update_self] using
        (measurable_snd : Measurable (fun p : Path × ℝ => p.2))
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm,?_⟩
  change (μ.prod ν).map _ = μ
  rw [←hu.map_eq,Measure.map_map hm hu.measurable]
  exact hh.map_eq

theorem refresh_integral {ν : Measure ℝ} [IsProbabilityMeasure ν] (i : ℕ)
    {f : Path → ℝ} (hf : Integrable f (iidCoefficientMeasure ν)) :
    (∫ z, f z ∂iidCoefficientMeasure ν) =
      ∫ x, ∫ y, f (Function.update x i y) ∂ν ∂iidCoefficientMeasure ν := by
  have h := refresh_preserving ν i
  rw [← h.map_eq] at hf ⊢
  have hi := (integrable_map_measure hf.aestronglyMeasurable h.measurable.aemeasurable).mp hf
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  have hu := integral_prod _ hi
  rw [h.map_eq]
  exact hu

end KacChapterSeven
