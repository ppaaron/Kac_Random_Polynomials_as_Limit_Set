import KacSecondMomentLimitSet.SecondMomentShortAnnulusTail
import KacFiniteMomentLimitSet.SublinearDyadicDegree
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem second_moment_adaptive_short_annuli_ae
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    (F : ℕ → Finset (Bool × ℕ)) {A : ℝ} (hA : 0 ≤ A)
    (hCard : ∀ᶠ b : ℕ in atTop, ((F b).card : ℝ) ≤ A * dyadicLogScale b)
    (hScales : ∀ᶠ b : ℕ in atTop, ∀ s ∈ F b, (dyadicLogScale b) ^ 3 ≤ (2 : ℝ) ^ s.2)
    (hDegree : ∀ ρ > 0, ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, 2 ^ b ≤ n → ∀ s ∈ F b,
      ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * dyadicLogScale b / 8⌉₊ : ℝ)⌉₊ ≤ n + 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ S ⊆ F b,
        (S.card : ℝ) ≤ δ * dyadicLogScale b →
        (∑ s ∈ S, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) ≤
          ρ * dyadicLogScale b := by
  classical
  obtain ⟨K, hK, δ, hδ, t₀, ht₀, T₁, hT₁, hTail⟩ :=
    second_moment_short_annulus_set_tail hM hMean hSecond α hα hA hρ (by norm_num : (0 : ℝ) < 2)
  refine ⟨δ, hδ, ?_⟩
  let Q (b : ℕ) (ξ : ℕ → ℝ) : Prop :=
    ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ S ⊆ F b,
      (S.card : ℝ) ≤ δ * dyadicLogScale b →
        (∑ s ∈ S, (dyadicShallowAnnulusCount α (reverseCoefficientPrefix n ξ) n s : ℝ)) ≤ ρ * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set (ℕ → ℝ),
      (iidCoefficientMeasure ν).real E ≤ K * Real.exp (-dyadicLogScale b) ∧ ∀ ξ ∉ E, Q b ξ := by
    filter_upwards [hCard, hScales, hDegree ρ hρ,
      dyadicLogScale_tendsto.eventually (eventually_ge_atTop T₁),
      dyadicLogScale_tendsto.eventually (eventually_large_shallow_scale_geometry ht₀)]
      with b hCard hScales hDegree hT hScale
    let N := Finset.Ico (2 ^ b) (2 * 2 ^ b)
    let G (n : ℕ) : Set (ℕ → ℝ) := {ξ | ∃ S ⊆ F b,
      (S.card : ℝ) ≤ δ * dyadicLogScale b ∧
        ρ * dyadicLogScale b ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}
    let E (n : N) := reverseCoefficientPrefix n.val ⁻¹' G n.val
    have hEach (n : N) : (iidCoefficientMeasure ν).real (E n) ≤ K * Real.exp (-(2 * dyadicLogScale b)) := by
      have hBound := hTail (F b) n.val (dyadicLogScale b) hT hCard
        (fun s hs => (hScale s.2 (hScales s hs)).2) hScales
        (hDegree n.val (Finset.mem_Ico.mp n.property).1)
      exact (measureReal_preimage_le_of_preserving (measurePreserving_reverseCoefficientPrefix ν n.val) (G n.val)).trans hBound
    refine ⟨⋃ n : N, E n, ?_, ?_⟩
    · calc
        _ ≤ ∑ n : N, (iidCoefficientMeasure ν).real (E n) := measureReal_iUnion_fintype_le E
        _ ≤ ∑ _n : N, K * Real.exp (-(2 * dyadicLogScale b)) := sum_le_sum (fun n _ => hEach n)
        _ = K * Real.exp (-dyadicLogScale b) := by
          have hCardN : N.card = 2 ^ b := by dsimp only [N]; rw [Nat.card_Ico]; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hCardN, nsmul_eq_mul]
          rw [← dyadicLogScale_exp]
          calc
            _ = K * (Real.exp (dyadicLogScale b) * Real.exp (-(2 * dyadicLogScale b))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · intro ξ hOutside n hn S hSF hSmall
      apply (lt_of_not_ge ?_).le
      intro hCount
      exact hOutside (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, S, hSF, hSmall, hCount⟩)
  have hSum : Summable (fun b => K * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using
      (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left K
  exact ae_eventually_of_eventually_summable_exceptions Q _ hSum hExceptions

end KacSecondMomentLimitSet
