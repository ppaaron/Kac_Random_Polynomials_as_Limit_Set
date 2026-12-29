import KacSecondMomentLimitSet.UnitContinuousIndicatorApproximation
import KacSecondMomentLimitSet.UnitProductApproximation

set_option autoImplicit false

open MeasureTheory Set BoundedContinuousFunction

namespace KacSecondMomentLimitSet

noncomputable def rectangleContinuousProduct {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) : α × β →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,continuous_snd⟩

theorem rectangle_continuous_product_probability_error
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    {μ : Measure (α × β)} [IsProbabilityMeasure μ]
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : α →ᵇ ℝ) (g : β →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    |μ.real (A ×ˢ B) - ∫ p, rectangleContinuousProduct f g p ∂ μ| ≤
      (∫ x, |A.indicator (fun _ => (1 : ℝ)) x-f x| ∂ μ.map Prod.fst) +
        ∫ y, |B.indicator (fun _ => (1 : ℝ)) y-g y| ∂ μ.map Prod.snd := by
  classical
  let F := rectangleContinuousProduct f g
  let I : α × β → ℝ := (A ×ˢ B).indicator (fun _ => 1)
  let U : α × β → ℝ := fun p => |A.indicator (fun _ => (1 : ℝ)) p.1 - f p.1|
  let V : α × β → ℝ := fun p => |B.indicator (fun _ => (1 : ℝ)) p.2 - g p.2|
  have hI : Integrable I μ := (integrable_const 1).indicator (hA.prod hB)
  have hF : Integrable F μ := F.integrable (μ := μ)
  have hU : Integrable U μ := by
    have hIFst : Integrable (fun p : α × β => A.indicator (fun _ => (1 : ℝ)) p.1) μ := by
      convert (integrable_const (μ := μ) (1 : ℝ)).indicator (hA.preimage measurable_fst) using 1
    exact (hIFst.sub ((f.compContinuous ⟨Prod.fst,continuous_fst⟩).integrable (μ := μ))).abs
  have hV : Integrable V μ := by
    have hISnd : Integrable (fun p : α × β => B.indicator (fun _ => (1 : ℝ)) p.2) μ := by
      convert (integrable_const (μ := μ) (1 : ℝ)).indicator (hB.preimage measurable_snd) using 1
    exact (hISnd.sub ((g.compContinuous ⟨Prod.snd,continuous_snd⟩).integrable (μ := μ))).abs
  have hPoint (p : α × β) : |I p-F p| ≤ U p+V p := by
    have hId : I p = A.indicator (fun _ => (1 : ℝ)) p.1 * B.indicator (fun _ => (1 : ℝ)) p.2 := by
      by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [I,ha,hb]
    rw [hId]
    change |A.indicator (fun _ => (1 : ℝ)) p.1 * B.indicator (fun _ => (1 : ℝ)) p.2-f p.1*g p.2| ≤ _
    apply abs_product_sub_product_le_unit
    · by_cases hb : p.2 ∈ B <;> simp [hb]
    · rw [abs_of_nonneg (hf p.1).1]
      exact (hf p.1).2
  have hMapA : (∫ p, U p ∂ μ) = ∫ x, |A.indicator (fun _ => (1 : ℝ)) x-f x| ∂ μ.map Prod.fst := by
    rw [integral_map measurable_fst.aemeasurable
      (((measurable_const.indicator hA).sub f.continuous.measurable).abs.aestronglyMeasurable)]
  have hMapB : (∫ p, V p ∂ μ) = ∫ y, |B.indicator (fun _ => (1 : ℝ)) y-g y| ∂ μ.map Prod.snd := by
    rw [integral_map measurable_snd.aemeasurable
      (((measurable_const.indicator hB).sub g.continuous.measurable).abs.aestronglyMeasurable)]
  have hIntegralI : (∫ p, I p ∂ μ) = μ.real (A ×ˢ B) := integral_indicator_one (hA.prod hB)
  calc
    _ = |(∫ p, I p ∂ μ) - ∫ p, F p ∂ μ| := by rw [hIntegralI]
    _ = |∫ p, I p-F p ∂ μ| := congrArg abs (integral_sub hI hF).symm
    _ ≤ ∫ p, |I p-F p| ∂ μ := abs_integral_le_integral_abs
    _ ≤ ∫ p, U p+V p ∂ μ := integral_mono (hI.sub hF).abs (hU.add hV) hPoint
    _ = (∫ p, U p ∂ μ)+(∫ p, V p ∂ μ) := integral_add hU hV
    _ = _ := by rw [hMapA,hMapB]

end KacSecondMomentLimitSet
