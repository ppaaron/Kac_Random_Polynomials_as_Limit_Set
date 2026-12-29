import KacSecondMomentLimitSet.EndpointBudgetSummability
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory Filter Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem second_moment_dyadic_endpoint_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᵐ sample ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ reverse σ : Bool,
        (realRootCount (kacPolynomial (fun j => (rowSign σ) ^ j * endpointCoefficientRow reverse n sample j) n)
          (Icc (1 - (2 : ℝ) ^ endpointSpatialDepth B (dyadicLogScale b) / (2 : ℝ) ^ b) 1) : ℝ) ≤ ε * dyadicLogScale b := by
  let Good (b : ℕ) (sample : ℕ → ℝ) : Prop :=
    ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ reverse σ : Bool,
      (realRootCount (kacPolynomial (fun j => (rowSign σ) ^ j * endpointCoefficientRow reverse n sample j) n)
        (Icc (1 - (2 : ℝ) ^ endpointSpatialDepth B (dyadicLogScale b) / (2 : ℝ) ^ b) 1) : ℝ) ≤ ε * dyadicLogScale b
  apply ae_eventually_of_eventually_summable_exceptions Good endpointSummableBudget summable_endpoint_budget
  filter_upwards [second_moment_endpoint_summable_probability hM hMean hSecond hB hε,
    dyadicLogScale_tendsto.eventually (endpointRootThreshold_total_le hB.le hε)] with b hProb hTotal
  refine ⟨endpointBlockRootEvent b (endpointSpatialDepth B (dyadicLogScale b))
    (endpointRootThreshold B ε (dyadicLogScale b)), hProb, ?_⟩
  intro sample hOutside n hn reverse σ
  have hNot : ¬ (endpointSpatialDepth B (dyadicLogScale b) + 1) * endpointRootThreshold B ε (dyadicLogScale b) ≤
      realRootCount (kacPolynomial (fun j => (rowSign σ) ^ j * endpointCoefficientRow reverse n sample j) n)
        (Icc (1 - (2 : ℝ) ^ endpointSpatialDepth B (dyadicLogScale b) / (2 : ℝ) ^ b) 1) := by
    intro hBad
    exact hOutside ⟨n, hn, reverse, σ, hBad⟩
  have hLe := Nat.cast_le (α := ℝ).mpr (Nat.le_of_lt (Nat.lt_of_not_ge hNot))
  have hCast : (((endpointSpatialDepth B (dyadicLogScale b) + 1) * endpointRootThreshold B ε (dyadicLogScale b) : ℕ) : ℝ) ≤
      ε * dyadicLogScale b := by
    simpa only [endpointSpatialCount, Nat.cast_mul] using hTotal
  exact hLe.trans hCast

theorem second_moment_power_endpoint_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᵐ sample ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ reverse σ : Bool,
        (realRootCount (kacPolynomial (fun j => (rowSign σ) ^ j * endpointCoefficientRow reverse n sample j) n)
          (Icc (1 - (dyadicLogScale b) ^ B / (2 : ℝ) ^ b) 1) : ℝ) ≤ ε * dyadicLogScale b := by
  filter_upwards [second_moment_dyadic_endpoint_ae hM hMean hSecond hB hε] with sample hSample
  filter_upwards [hSample, dyadicLogScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with b hb hT
  intro n hn reverse σ
  apply (Nat.cast_le (α := ℝ).mpr (realRootCount_mono _ ?_)).trans (hb n hn reverse σ)
  intro x hx
  exact ⟨(by
    have hP := (endpointSpatialDepth_power_bounds hB.le hT).1
    have hh := div_le_div_of_nonneg_right hP (show (0 : ℝ) ≤ (2 : ℝ) ^ b by positivity)
    linarith only [hh, hx.1]), hx.2⟩

end KacSecondMomentLimitSet
