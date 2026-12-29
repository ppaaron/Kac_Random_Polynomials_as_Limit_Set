import KacFiniteMomentLimitSet.InitialTanhAE
import KacFiniteMomentLimitSet.FiniteMomentMiddleTanhAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem realRootCount_Icc_split_le (P : Polynomial ℝ) (a m b : ℝ) :
    realRootCount P (Icc a b) ≤ realRootCount P (Icc a m) + realRootCount P (Icc m b) := by
  have hSub : Icc a b ⊆ Icc a m ∪ Icc m b := by
    intro x hx
    rcases le_total x m with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩
  exact (realRootCount_mono P hSub).trans (realRootCount_union_le P _ _)

theorem finite_moment_sublinear_tanh_one_event
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hMean0 : (∫ x : ℝ, x ∂ν) = 0) (hSecond1 : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (s : ℕ → ℝ) (hs : ∀ᶠ b : ℕ in atTop, 0 ≤ s b)
    (hRatio : Tendsto (fun b => s b / dyadicLogScale b) atTop (𝓝 0)) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      (∑ σ : Bool, (realRootCount
        (kacPolynomial (fun i => α σ i * reverseCoefficientPrefix n ξ i) n)
        (Icc 0 (Real.tanh (s b))) : ℝ)) ≤ ρ * dyadicLogScale b := by
  filter_upwards [finite_moment_initial_tanh_one_event hp hM hMean0 hSecond1 α hα,
    finite_moment_sublinear_middle_tanh_one_event hp hM hMean0 hSecond1 α hα s hs hRatio]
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

end KacFiniteMomentLimitSet
