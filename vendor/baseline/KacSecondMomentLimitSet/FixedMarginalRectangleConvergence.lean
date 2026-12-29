import KacSecondMomentLimitSet.RectangleContinuousApproximation
import Mathlib.MeasureTheory.Measure.Portmanteau

set_option autoImplicit false

open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Topology

namespace KacSecondMomentLimitSet

theorem fixed_marginal_rectangle_probability_tendsto
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [NormalSpace α] [NormalSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.WeaklyRegular] [ν.WeaklyRegular]
    (Q : ℕ → ProbabilityMeasure (α × β)) (Q₀ : ProbabilityMeasure (α × β))
    (hWeak : Tendsto Q atTop (𝓝 Q₀))
    (hFst : ∀ n, (Q n : Measure (α × β)).map Prod.fst = μ)
    (hSnd : ∀ n, (Q n : Measure (α × β)).map Prod.snd = ν)
    (hFst₀ : (Q₀ : Measure (α × β)).map Prod.fst = μ)
    (hSnd₀ : (Q₀ : Measure (α × β)).map Prod.snd = ν)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => (Q n : Measure (α × β)).real (A ×ˢ B)) atTop
      (𝓝 ((Q₀ : Measure (α × β)).real (A ×ˢ B))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f,hf,hfError⟩ := exists_unit_bounded_continuous_indicator_approximation (μ := μ) hA
    (show 0 < ε/8 by positivity)
  obtain ⟨g,hg,hgError⟩ := exists_unit_bounded_continuous_indicator_approximation (μ := ν) hB
    (show 0 < ε/8 by positivity)
  let F := rectangleContinuousProduct f g
  have hError (R : Measure (α × β)) [IsProbabilityMeasure R]
      (hRFst : R.map Prod.fst = μ) (hRSnd : R.map Prod.snd = ν) :
      |R.real (A ×ˢ B) - ∫ p, F p ∂ R| ≤ ε/4 := by
    have h := rectangle_continuous_product_probability_error (μ := R) hA hB f g hf hg
    rw [hRFst,hRSnd] at h
    exact h.trans (by linarith only [hfError,hgError])
  have hIntegral := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) F
  have hNear := (Metric.tendsto_nhds.mp hIntegral) (ε/4) (by positivity)
  filter_upwards [hNear] with n hn
  have hN := hError (Q n) (hFst n) (hSnd n)
  have hZero := hError Q₀ hFst₀ hSnd₀
  rw [Real.dist_eq] at hn ⊢
  have hTri₁ := abs_sub_le ((Q n : Measure (α × β)).real (A ×ˢ B))
    (∫ p, F p ∂ (Q n : Measure (α × β))) ((Q₀ : Measure (α × β)).real (A ×ˢ B))
  have hTri₂ := abs_sub_le (∫ p, F p ∂ (Q n : Measure (α × β)))
    (∫ p, F p ∂ (Q₀ : Measure (α × β))) ((Q₀ : Measure (α × β)).real (A ×ˢ B))
  rw [abs_sub_comm ((Q₀ : Measure (α × β)).real (A ×ˢ B))] at hZero
  linarith only [hN,hZero,hn,hTri₁,hTri₂,hε]

end KacSecondMomentLimitSet
