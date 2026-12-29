import KacSecondMomentLimitSet.DeletedCellParameters
import KacSecondMomentLimitSet.SecondMomentRareBlockBudgets
import KacSecondMomentLimitSet.CoupledGeometricPaths

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_common_deleted_cell_representation
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    {C₀ ε δ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hδ : 0 < δ)
    (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 1 / 4) :
    ∃ m₀ : ℕ+, ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = iidCoefficientMeasure ν ∧ Q.map Prod.snd = gaussianCoefficientMeasure ∧
      ∀ (K M : ℕ) (u T : ℝ), 0 ≤ T → (K : ℝ) ≤ C₀ * T → ρ ≤ u →
        (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ u - ρ →
        ∃ E : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))), MeasurableSet E ∧
          (Measure.infinitePi (fun _ : ℕ => Q)).real E ≤ Real.exp (-T) + Real.exp (-(δ / 32 * T)) ∧
          ∀ sample ∉ E, ∀ N : ℕ,
            N + 1 ≤ growingBlockStart (geometricBlockLength m₀) K → ∀ σ : Bool,
            ∃ F : Finset (Fin M), (F.card : ℝ) ≤ δ * T ∧
              ∀ j ∉ F, ∀ z ∈ closedRealTube (u + (j.val : ℝ)) (u + (j.val : ℝ) + 1) ρ,
                ‖(Complex.cosh z)⁻¹ *
                  ((kacPolynomial (geometricOriginalPath m₀ sample) N).eval₂ Complex.ofRealHom ((β σ : ℂ) * Complex.tanh z) -
                    (kacPolynomial (geometricGaussianPath m₀ sample) N).eval₂ Complex.ofRealHom ((β σ : ℂ) * Complex.tanh z))‖ ≤ ε := by
  classical
  obtain ⟨cut, w, η₀, η₁, hCut, hw, hη₀, hη₁, hError, hηEq, hBudget⟩ := exists_deleted_cell_parameters hε hδ hρ
  obtain ⟨n₀, hn₀, Q, hQ, hFirst, hGaussian, hBlockBudget⟩ :=
    second_moment_rare_block_budgets hM hMean hSecond β hβ hCut hC₀ hη₀ hη₁
  letI : IsProbabilityMeasure Q := hQ
  let m₀ : ℕ+ := ⟨n₀, zero_lt_one.trans_le hn₀⟩
  let d := geometricBlockLength (m₀ : ℕ)
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hd (k : ℕ) : n₀ ≤ d k := geometricBlockLength_lower n₀ k
  refine ⟨m₀, Q, hQ, hFirst, hGaussian, ?_⟩
  intro K M u T hT hK hu hInitial
  have hCard : ((range K).card : ℝ) ≤ C₀ * T := by simpa only [card_range] using hK
  have hProbabilities := hBlockBudget d hd (range K) T hT hCard
  let Amp (k : ℕ) (sample : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := prefixBlockAmplitude β (d k) (sample k)
  let W (k : ℕ) (sample : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := logPrefixBlockAmplitude β (d k) (sample k)
  let bad (k : ℕ) : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := {sample | cut ≤ Amp k sample}
  let Ebad : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := {sample | η₀ * T ≤ ∑ k ∈ range K, (bad k).indicator (fun _ => (1 : ℝ)) sample}
  let Eweight : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := {sample | η₁ * T ≤ ∑ k ∈ range K, (bad k).indicator (W k) sample}
  have hBad (k : ℕ) : MeasurableSet (bad k) := measurableSet_le measurable_const
    ((measurable_prefixBlockAmplitude β (d k)).comp (measurable_pi_apply k))
  have hW (k : ℕ) : Measurable (W k) := (measurable_logPrefixBlockAmplitude β (d k)).comp (measurable_pi_apply k)
  have hEbad : MeasurableSet Ebad := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun k _ => measurable_const.indicator (hBad k)))
  have hEweight : MeasurableSet Eweight := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun k _ => (hW k).indicator (hBad k)))
  have hPbad : R.real Ebad ≤ Real.exp (-T) := hProbabilities.1
  have hPweight : R.real Eweight ≤ Real.exp (-(δ / 32 * T)) := by
    have hh : R.real Eweight ≤ Real.exp (-(η₁ / 4 * T)) := hProbabilities.2
    exact hh.trans_eq (by rw [hηEq]; congr 1; ring)
  refine ⟨Ebad ∪ Eweight, hEbad.union hEweight,
    (measureReal_union_le _ _).trans (add_le_add hPbad hPweight), ?_⟩
  intro sample hOutside N hEnd σ
  let A (k : ℕ) := Amp k sample
  have hNoCount : ¬ η₀ * T ≤ ∑ k ∈ range K, (bad k).indicator (fun _ => (1 : ℝ)) sample :=
    fun h => hOutside (Or.inl h)
  have hNoWeight : ¬ η₁ * T ≤ ∑ k ∈ range K, (bad k).indicator (W k) sample :=
    fun h => hOutside (Or.inr h)
  have hCount : ((geometricBadLabels A cut K).card : ℝ) ≤ η₀ * T := by
    have hh := (lt_of_not_ge hNoCount).le
    have hEq := bad_amplitude_indicator_sum_eq_card Amp cut K sample
    change (∑ k ∈ range K, (bad k).indicator (fun _ => (1 : ℝ)) sample) = _ at hEq
    rw [hEq] at hh
    rw [geometricBadLabels_card]
    exact hh
  have hWeight : (∑ k ∈ range K, if cut ≤ A k then Real.log (max 1 (A k)) else 0) ≤ η₁ * T := by
    have hh := (lt_of_not_ge hNoWeight).le
    simpa only [Set.indicator_apply, Set.mem_setOf_eq, bad, W, A, Amp, logPrefixBlockAmplitude] using hh
  have hBudgetNow := hBudget T ((geometricBadLabels A cut K).card : ℝ)
    (∑ k ∈ range K, if cut ≤ A k then Real.log (max 1 (A k)) else 0) hT hCount hWeight
  have hPrefix (k : ℕ) (_hk : k < K) (r : ℕ) (hr : r ≤ geometricBlockLength m₀ k) :
      |∑ i ∈ range r, signedCoefficientDifference (β σ) (geometricOriginalPath m₀ sample) (geometricGaussianPath m₀ sample)
        (growingBlockStart (geometricBlockLength m₀) k + i)| ≤ A k * Real.sqrt (geometricBlockLength m₀ k : ℝ) :=
    growing_block_absolute_signed_prefix_le (geometricBlockLength_pos m₀.pos) β hβ sample k σ hr
  obtain ⟨F, hF, hApprox⟩ := geometric_signed_deleted_cell_approximation m₀.pos N K M (β σ)
    (geometricOriginalPath m₀ sample) (geometricGaussianPath m₀ sample) A hEnd hw hρ hρSmall hu hCut.le
    (fun k => prefixBlockAmplitude_nonneg β (d k) (sample k)) hInitial hPrefix
  exact ⟨F, hF.trans hBudgetNow, fun j hj z hz => (hApprox j hj z hz).trans hError⟩

end KacSecondMomentLimitSet
