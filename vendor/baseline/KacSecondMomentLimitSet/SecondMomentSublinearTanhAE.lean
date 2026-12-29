import KacFiniteMomentLimitSet.FiniteMomentSublinearTanhAE
import KacSecondMomentLimitSet.InitialTanhAE
import KacSecondMomentLimitSet.SecondMomentMiddleTanhAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem second_moment_sublinear_tanh_one_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (s : ℕ → ℝ) (hs : ∀ᶠ b : ℕ in atTop, 0 ≤ s b)
    (hRatio : Tendsto (fun b => s b / dyadicLogScale b) atTop (𝓝 0)) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc 0 (Real.tanh (s b))) : ℝ)) ≤ ρ * dyadicLogScale b := by
  filter_upwards [second_moment_initial_tanh_one_event hM hMean0 hSecond1 α hα,
    second_moment_sublinear_middle_tanh_one_event hM hMean0 hSecond1 α hα s hs hRatio]
    with ξ hInitial hMiddle
  intro ρ hρ
  filter_upwards [hInitial (ρ / 2) (half_pos hρ), hMiddle (ρ / 2) (half_pos hρ)] with b hI hM
  intro n hn
  have hSplit : (∑ σ : Bool, (realRootCount
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      (Icc 0 (Real.tanh (s b))) : ℝ)) ≤
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc 0 (Real.tanh (3 * Real.log (dyadicLogScale b)))) : ℝ)) +
      ∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc (Real.tanh (3 * Real.log (dyadicLogScale b))) (Real.tanh (s b))) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro σ _
    exact_mod_cast realRootCount_Icc_split_le
      (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
      0 (Real.tanh (3 * Real.log (dyadicLogScale b))) (Real.tanh (s b))
  exact hSplit.trans ((add_le_add (hI n hn) (hM n hn)).trans_eq (by ring))

end KacSecondMomentLimitSet
