import KacSecondMomentLimitSet.UnitAnnulusRows
import KacSecondMomentLimitSet.SecondMomentShortAnnulusTail

set_option autoImplicit false

open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_short_unit_cell_set_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∃ t₀ > 0, ∃ T₁ > 0,
      ∀ (N n : ℕ) (T a : ℝ) (σ : Bool), T₁ ≤ T → (N : ℝ) ≤ A * T → 2 ≤ a →
        (∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)), 2 / (2 : ℝ) ^ s.2 ≤ t₀) →
        (∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)), T ^ 3 ≤ (2 : ℝ) ^ s.2) →
        (∀ s ∈ unitAnnulusRows a σ (univ : Finset (Fin N)),
          ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 2) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
        (iidCoefficientMeasure ν).real
          {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
            ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
              (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)} ≤
          K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨K, hK, δ, hδ, t₀, ht₀, T₁, hT₁, hTail⟩ := second_moment_short_annulus_set_tail
    hM hMean hSecond α hα (show 0 ≤ 16 * A by positivity) (half_pos hρ) hD
  refine ⟨K, hK, δ / 16, by positivity, t₀, ht₀, T₁, hT₁, ?_⟩
  intro N n T a σ hT hN ha hSmall hScales hCut
  let F := unitAnnulusRows a σ (univ : Finset (Fin N))
  have hFCard : (F.card : ℝ) ≤ (16 * A) * T := by
    have hh : (F.card : ℝ) ≤ 16 * (N : ℝ) := by
      exact_mod_cast (unitAnnulusRows_card a σ (univ : Finset (Fin N))).trans_eq (by simp)
    nlinarith only [hh, hN]
  have hProbability := hTail F n T hT hFCard hSmall hScales hCut
  refine (measureReal_mono (show
      {ξ : ℕ → ℝ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ (δ / 16) * T ∧
        ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
          (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)} ⊆
      {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧
        (ρ / 2) * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} from ?_)).trans hProbability
  rintro ξ ⟨B, hB, hRoots⟩
  let S := unitAnnulusRows a σ B
  have hSSub : S ⊆ F := unitAnnulusRows_mono a σ (Finset.subset_univ _)
  have hSCard : (S.card : ℝ) ≤ δ * T := by
    have hh : (S.card : ℝ) ≤ 16 * B.card := by exact_mod_cast unitAnnulusRows_card a σ B
    nlinarith only [hh, hB]
  have hRootBound : (∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
      (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)) ≤
      2 * ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ) := by
    exact_mod_cast unit_cell_root_sum_le_annulus_rows ha α ξ n σ B
  exact ⟨S, hSSub, hSCard, by linarith only [hRoots, hRootBound]⟩

end KacSecondMomentLimitSet
