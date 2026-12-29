import KacSecondMomentLimitSet.SecondMomentAnnulusCountTail
import KacSecondMomentLimitSet.FiniteSubsetExponentialUnion
import KacSecondMomentLimitSet.AmplitudeForwardTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_short_annulus_set_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∃ t₀ > 0, ∃ T₁ > 0,
      ∀ (F : Finset (Bool × ℕ)) (n : ℕ) (T : ℝ),
      T₁ ≤ T → (F.card : ℝ) ≤ A * T →
      (∀ s ∈ F, 2 / (2 : ℝ) ^ s.2 ≤ t₀) →
      (∀ s ∈ F, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ F, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧
          ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ≤
        K * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, hL, hBackend⟩ := second_moment_dyadic_annulus_count_tail hM hMean hSecond α hα
  let B := D + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRate : 0 < D + A * Real.log 2 :=
    add_pos_of_pos_of_nonneg hD (mul_nonneg hA (Real.log_nonneg (by norm_num)))
  obtain ⟨t₀, ht₀, δ, hδ, T₁, hT₁, hTail⟩ := hBackend B hB ρ hρ (D + A * Real.log 2) hRate
  let C := Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν))
  refine ⟨C + 1024, by dsimp only [C]; positivity, δ, hδ, t₀, ht₀, T₁, hT₁, ?_⟩
  intro F n T hTlarge hCard ht hScales hCut
  have hTnonneg : 0 ≤ T := (hT₁.trans_le hTlarge).le
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T}
  let E (S : Finset (Bool × ℕ)) : Set (ℕ → ℝ) := G ∩
    {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
  let O : Set (ℕ → ℝ) := {ξ | B * T ≤ ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)}
  have hRoots : (iidCoefficientMeasure ν).real
      {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧ ξ ∈ E S} ≤ 1024 * Real.exp (-(D * T)) := by
    apply finite_subset_exponential_union_bound F E (by norm_num) hCard
    intro S hSF hSmall
    exact hTail S n T hTlarge hSmall (fun s hs => ht s (hSF hs))
      (fun s hs => hScales s (hSF hs)) (fun s hs => hCut s (hSF hs))
  have hOut : (iidCoefficientMeasure ν).real O ≤ C * Real.exp (-(D * T)) := by
    refine (forward_amplitude_budget_tail (zero_lt_one.trans_le hL) hM n (B * T)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    dsimp only [B]
    nlinarith only [hTnonneg]
  have hSub :
      {ξ : ℕ → ℝ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧
        ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ⊆
      O ∪ {ξ | ∃ S ⊆ F, (S.card : ℝ) ≤ δ * T ∧ ξ ∈ E S} := by
    rintro ξ ⟨S, hSF, hSmall, hCount⟩
    by_cases hG : ξ ∈ G
    · exact Or.inr ⟨S, hSF, hSmall, hG, hCount⟩
    · apply Or.inl
      change B * T ≤ ∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)
      exact (lt_of_not_ge hG).le
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hOut hRoots).trans_eq (by ring)))

end KacSecondMomentLimitSet
