import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

set_option autoImplicit false

open MeasureTheory Set BoundedContinuousFunction

namespace KacSecondMomentLimitSet

theorem abs_sub_unit_clip_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (y : ℝ) :
    |x - min (max y 0) 1| ≤ |x-y| := by
  have hMax : |max x 0-max y 0| ≤ |x-y| := (abs_max_sub_max_le_max x 0 y 0).trans (by simp)
  rw [max_eq_left hx₀] at hMax
  have hMin : |min x 1-min (max y 0) 1| ≤ |x-max y 0| := (abs_min_sub_min_le_max x 1 (max y 0) 1).trans (by simp)
  rw [min_eq_left hx₁] at hMin
  exact hMin.trans hMax

theorem exists_unit_bounded_continuous_indicator_approximation
    {α : Type*} [TopologicalSpace α] [NormalSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    {A : Set α} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : α →ᵇ ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∫ x, |A.indicator (fun _ => (1 : ℝ)) x - f x| ∂ μ) ≤ ε := by
  classical
  have hI : Integrable (A.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hA
  obtain ⟨g,hg,hgInt⟩ := hI.exists_boundedContinuous_integral_sub_le hε
  let f : α →ᵇ ℝ := (g ⊔ 0) ⊓ 1
  have hRange (x : α) : 0 ≤ f x ∧ f x ≤ 1 := by
    change 0 ≤ min (max (g x) 0) 1 ∧ min (max (g x) 0) 1 ≤ 1
    exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
  refine ⟨f,hRange,?_⟩
  have hIntF : Integrable (fun x => |A.indicator (fun _ => (1 : ℝ)) x - f x|) μ := (hI.sub (f.integrable (μ := μ))).abs
  have hIntG : Integrable (fun x => |A.indicator (fun _ => (1 : ℝ)) x - g x|) μ := (hI.sub hgInt).abs
  apply (integral_mono hIntF hIntG ?_).trans
    (by simpa only [Real.norm_eq_abs] using hg)
  intro x
  apply abs_sub_unit_clip_le
  · by_cases hx : x ∈ A <;> simp [hx]
  · by_cases hx : x ∈ A <;> simp [hx]

end KacSecondMomentLimitSet
