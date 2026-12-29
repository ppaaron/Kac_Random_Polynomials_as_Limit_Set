import KacSecondMomentLimitSet.OutlierCount
import KacSecondMomentLimitSet.InitialCompactTail
import KacFiniteMomentLimitSet.DyadicUniformCountAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem second_moment_initial_compact_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hrR : r < Real.exp (-2 * c)) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n) (Icc 0 r) : ℝ)) ≤
        ρ * dyadicLogScale b := by
  apply dyadic_uniform_count_one_event (fun ξ n _ =>
    ∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n) (Icc 0 r) : ℝ))
  intro ρ hρ
  obtain ⟨K, _hK, hTail⟩ := second_moment_initial_compact_count_tail hM hMean0 hSecond1 α hα
    hc hr hrR hρ (by norm_num : (0 : ℝ) < 2)
  apply dyadic_uniform_count_ae_of_tail (fun ξ n _ =>
    ∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n) (Icc 0 r) : ℝ)) (K := K)
  filter_upwards [hTail] with T hT
  intro n hn
  let B : Set (ℕ → ℝ) := {ξ | ρ * T ≤
    ∑ σ : Bool, (realRootCount (kacPolynomial (fun i => α σ i * ξ i) n) (Icc 0 r) : ℝ)}
  exact (measureReal_preimage_le_of_preserving (measurePreserving_reverseCoefficientPrefix ν n) B).trans
    (hT n hn)

end KacSecondMomentLimitSet
