import Mathlib

/-! Integrals along possibly non-nested measurable sets that eventually cover each point. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem setLIntegral_eq_of_eventual_cover {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {A : ℕ → Set α} {W : Set α} (hA : ∀ n, MeasurableSet (A n)) (hW : MeasurableSet W)
    (hsub : ∀ n, A n ⊆ W) (hcover : ∀ x ∈ W, ∀ᶠ n in atTop, x ∈ A n)
    {v : ℝ≥0∞} (hv : Tendsto (fun n => ∫⁻ x in A n, f x ∂μ) atTop (𝓝 v)) :
    (∫⁻ x in W, f x ∂μ) = v := by
  let F (n : ℕ) := (A n).indicator f
  have hF (n : ℕ) : Measurable (F n) := hf.indicator (hA n)
  have he (n : ℕ) : (∫⁻ x, F n x ∂μ) = ∫⁻ x in A n, f x ∂μ :=
    lintegral_indicator (hA n) f
  have hlim : Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 v) := by
    simp_rw [he]
    exact hv
  have hpoint (x : α) : liminf (fun n => F n x) atTop = W.indicator f x := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ W
    · filter_upwards [hcover x hx] with n hn
      exact (indicator_of_mem hx f).trans (indicator_of_mem hn f).symm
    · exact Eventually.of_forall (fun n =>
        (indicator_of_notMem hx f).trans (indicator_of_notMem (fun hn => hx (hsub n hn)) f).symm)
  have hlower := lintegral_liminf_le (μ := μ) (u := atTop) hF
  rw [hlim.liminf_eq] at hlower
  simp_rw [hpoint] at hlower
  rw [lintegral_indicator hW] at hlower
  exact le_antisymm hlower (le_of_tendsto' hv (fun n => lintegral_mono_set (hsub n)))

end KacLimitSet2611
