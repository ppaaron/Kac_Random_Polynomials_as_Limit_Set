import Mathlib

set_option autoImplicit false

/-! Coordinate independence and exponential integrals pulled back from an
actual product-path law. These facts require the full joint distribution. -/

open MeasureTheory ProbabilityTheory

namespace KacFiniteMomentLimitSet

theorem product_path_coordinate_preserving {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {ν : Measure β} [IsProbabilityMeasure ν]
    {X : Ω → ι → β} (hX : MeasurePreserving X P (Measure.infinitePi (fun _ : ι => ν))) (i : ι) :
    MeasurePreserving (fun ω => X ω i) P ν :=
  (measurePreserving_eval_infinitePi (fun _ : ι => ν) i).comp hX

theorem product_path_coordinate_independent {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure β} [IsProbabilityMeasure ν]
    {X : Ω → ι → β} (hX : MeasurePreserving X P (Measure.infinitePi (fun _ : ι => ν))) :
    iIndepFun (fun i => fun ω => X ω i) P := by
  have hCoord (i : ι) := product_path_coordinate_preserving hX i
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hCoord i).measurable)]
  simp_rw [(fun i => (hCoord i).map_eq)]
  exact hX.map_eq

theorem exponential_integral_pullback {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {ν : Measure β} {X : Ω → β} (hX : MeasurePreserving X P ν)
    (f : β → ℝ) (hf : Measurable f) (t A : ℝ)
    (hOne : Integrable (fun x => Real.exp (t * f x)) ν ∧ mgf f ν t ≤ A) :
    Integrable (fun ω => Real.exp (t * f (X ω))) P ∧ mgf (fun ω => f (X ω)) P t ≤ A := by
  have hInt : Integrable (fun x => Real.exp (t * f x)) (P.map X) := by
    rw [hX.map_eq]
    exact hOne.1
  refine ⟨hInt.comp_measurable hX.measurable, ?_⟩
  have hLaw : HasLaw X ν P := ⟨hX.aemeasurable, hX.map_eq⟩
  have hMap := hLaw.integral_comp ((hf.const_mul t).exp.aestronglyMeasurable)
  simp only [Function.comp_apply] at hMap
  exact hMap.trans_le hOne.2

end KacFiniteMomentLimitSet
