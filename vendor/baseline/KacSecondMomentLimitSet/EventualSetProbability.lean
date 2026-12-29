import Mathlib

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace KacSecondMomentLimitSet

theorem tendsto_measureReal_of_ae_eventually_mem_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (E : ℕ → Set Ω) (F : Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hF : MeasurableSet F)
    (hEventually : ∀ᵐ sample ∂P, ∀ᶠ n : ℕ in atTop, sample ∈ E n ↔ sample ∈ F) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 (P.real F)) := by
  classical
  have hPoint : ∀ᵐ sample ∂P, Tendsto (fun n => (E n).indicator (fun _ => (1 : ℝ)) sample)
      atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) sample)) := by
    filter_upwards [hEventually] with sample hSample
    apply tendsto_const_nhds.congr'
    filter_upwards [hSample] with n hn
    by_cases hIn : sample ∈ F <;> simp [hIn, hn]
  have hBound (n : ℕ) : ∀ᵐ sample ∂P, ‖(E n).indicator (fun _ => (1 : ℝ)) sample‖ ≤ (1 : ℝ) := by
    exact ae_of_all _ (fun sample => by by_cases hIn : sample ∈ E n <;> simp [hIn])
  have hLimit := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => (measurable_const.indicator (hE n)).aestronglyMeasurable) (integrable_const 1) hBound hPoint
  have hIntegral (n : ℕ) : (∫ sample, (E n).indicator (fun _ => (1 : ℝ)) sample ∂P) = P.real (E n) := by
    rw [integral_indicator_const 1 (hE n)]
    simp only [smul_eq_mul, mul_one]
  have hIntegralF : (∫ sample, F.indicator (fun _ => (1 : ℝ)) sample ∂P) = P.real F := by
    rw [integral_indicator_const 1 hF]
    simp only [smul_eq_mul, mul_one]
  simpa only [hIntegral, hIntegralF] using hLimit

end KacSecondMomentLimitSet
