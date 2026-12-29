import KacChapterSeven.StageBlockBudgets
import KacSecondMomentLimitSet.SecondMomentGeometricRepresentation
import KacSecondMomentLimitSet.SecondMomentCommonCellRepresentation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentGeometricRepresentation.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_geometric_polynomial_representation
    {V : ℝ}
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    {C₀ D δ : ℝ} (hC₀ : 0 ≤ C₀) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ ε > 0, ∀ ρ ≥ 0, ρ ≤ 1 / 4 → ∀ η₁ > 0,
      ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∃ m₀ : ℕ+,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure β cut n) ≤ p) →
      ∀ (K N : ℕ) (u v T : ℝ), 0 ≤ T → (K : ℝ) ≤ C₀ * T →
          N + 1 ≤ growingBlockStart (geometricBlockLength m₀) K → u ≤ v → ρ ≤ u →
          (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ u - ρ →
          ∃ E : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))), MeasurableSet E ∧
            (Measure.infinitePi (fun _ : ℕ => Q)).real E ≤ 2 * Real.exp (-(D * T)) ∧
            ∀ sample ∉ E, ∀ σ : Bool,
              ∃ G : Set ℝ, IsCompact G ∧ G ⊆ Icc u v ∧ (connectedComponentsOfSet G).Finite ∧
                ((connectedComponentsOfSet G).ncard : ℝ) ≤ η₁ * T + 1 ∧
                ∃ F : Finset (Fin (realIntervalCellCount u v 1)), (F.card : ℝ) ≤ δ * T ∧
                  (∀ x ∈ Icc u v, x ∉ G → ∃ i ∈ F,
                    x ∈ Icc (realIntervalCellLeft u 1 i.val) (realIntervalCellLeft u 1 i.val + 1)) ∧
                  ∀ c e : ℝ, c ≤ e → Icc c e ⊆ G → ∃ P : ℝ[X], P.natDegree ≤ q ∧
                    ∀ z ∈ closedRealTube c e ρ,
                      ‖(Complex.cosh z)⁻¹ *
                          ((kacPolynomial (geometricOriginalPath m₀ sample) N).eval₂ Complex.ofRealHom ((β σ : ℂ) * Complex.tanh z) -
                            (kacPolynomial (geometricGaussianPath m₀ sample) N).eval₂ Complex.ofRealHom ((β σ : ℂ) * Complex.tanh z)) -
                        (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤ ε := by
  classical
  let B := D + 33 * C₀
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨q, hq, hParameters⟩ := exists_geometric_compression_parameters hB hδ
  refine ⟨q, hq, ?_⟩
  intro ε hε ρ hρ hρsmall η₁ hη₁
  obtain ⟨cut, w, η, hCut, hw, hη, hTolerance, hBudgetParameters⟩ := hParameters ε hε ρ hρ η₁ hη₁
  obtain ⟨p, hp, hBlocks⟩ := stage_independent_block_budgets (V := V) β hβ hCut hC₀ hη hD
  refine ⟨cut, p, hCut, hp, ?_⟩
  intro N₀
  obtain ⟨n₀, hn₀, hBudgetBlock⟩ := hBlocks N₀
  let m₀ : ℕ+ := ⟨n₀, zero_lt_one.trans_le hn₀⟩
  let d := geometricBlockLength (m₀ : ℕ)
  have hd (k : ℕ) : n₀ ≤ d k := geometricBlockLength_lower n₀ k
  refine ⟨m₀, ?_⟩
  intro ν _ hν Q hCouple hPrefix
  letI : IsProbabilityMeasure Q := hCouple.1
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hBlockBudget := hBudgetBlock ν hν Q hCouple hPrefix (ι := ℕ)
  intro K N u v T hT hK hEnd huv hu hInitial
  have hKCard : ((range K).card : ℝ) ≤ C₀ * T := by simpa only [card_range] using hK
  have hProbabilities := hBlockBudget d hd (range K) T hT hKCard
  let Amp (k : ℕ) (sample : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := prefixBlockAmplitude β (d k) (sample k)
  let W (k : ℕ) (sample : ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := logPrefixBlockAmplitude β (d k) (sample k)
  let bad (k : ℕ) : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := {sample | cut ≤ Amp k sample}
  let Ebad : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) :=
    {sample | η * T ≤ ∑ k ∈ range K, (bad k).indicator (fun _ => (1 : ℝ)) sample}
  let Eamp : Set (ℕ → ((ℕ → ℝ) × (ℕ → ℝ))) := {sample | B * T ≤ ∑ k ∈ range K, W k sample}
  have hBad (k : ℕ) : MeasurableSet (bad k) := measurableSet_le measurable_const
    ((measurable_prefixBlockAmplitude β (d k)).comp (measurable_pi_apply k))
  have hEbad : MeasurableSet Ebad := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun k _ => measurable_const.indicator (hBad k)))
  have hEamp : MeasurableSet Eamp := measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun k _ => (measurable_logPrefixBlockAmplitude β (d k)).comp (measurable_pi_apply k)))
  have hPbad : R.real Ebad ≤ Real.exp (-(D * T)) := hProbabilities.1
  have hPamp : R.real Eamp ≤ Real.exp (-(D * T)) := hProbabilities.2
  refine ⟨Ebad ∪ Eamp, hEbad.union hEamp,
    (measureReal_union_le _ _).trans ((add_le_add hPbad hPamp).trans_eq (by ring)), ?_⟩
  intro sample hSample σ
  let A (k : ℕ) := Amp k sample
  have hNoBad : ¬ η * T ≤ ∑ k ∈ range K, (bad k).indicator (fun _ => (1 : ℝ)) sample :=
    fun h => hSample (Or.inl h)
  have hNoAmp : ¬ B * T ≤ ∑ k ∈ range K, W k sample := fun h => hSample (Or.inr h)
  have hCount : ((geometricBadLabels A cut K).card : ℝ) ≤ η * T := by
    have hh := (lt_of_not_ge hNoBad).le
    have hEq := bad_amplitude_indicator_sum_eq_card Amp cut K sample
    change (∑ k ∈ range K, (bad k).indicator (fun _ => (1 : ℝ)) sample) = _ at hEq
    rw [hEq] at hh
    rw [geometricBadLabels_card]
    exact hh
  have hLog : (∑ k ∈ range K, Real.log (max 1 (A k))) ≤ B * T := (lt_of_not_ge hNoAmp).le
  have hBudgets := hBudgetParameters T ((geometricBadLabels A cut K).card : ℝ)
    (∑ k ∈ range K, Real.log (max 1 (A k))) hT hCount hLog
  have hPrefix (k : ℕ) (_hk : k < K) (r : ℕ) (hr : r ≤ geometricBlockLength m₀ k) :
      |∑ i ∈ range r, signedCoefficientDifference (β σ) (geometricOriginalPath m₀ sample) (geometricGaussianPath m₀ sample)
        (growingBlockStart (geometricBlockLength m₀) k + i)| ≤
      A k * Real.sqrt (geometricBlockLength m₀ k : ℝ) := by
    exact growing_block_absolute_signed_prefix_le (geometricBlockLength_pos m₀.pos) β hβ sample k σ hr
  obtain ⟨G, hCompact, hInside, hFinite, hComponents, F, hF, hCover, hApprox⟩ :=
    geometric_signed_polynomial_compression m₀.pos N K (β σ) (geometricOriginalPath m₀ sample) (geometricGaussianPath m₀ sample) A
      hEnd hw hρ hρsmall huv hu hCut.le hq (fun k => prefixBlockAmplitude_nonneg β (d k) (sample k)) hInitial hPrefix
  have hComponentsReal : ((connectedComponentsOfSet G).ncard : ℝ) ≤ (geometricBadLabels A cut K).card + 1 := by
    exact_mod_cast hComponents
  refine ⟨G, hCompact, hInside, hFinite, hComponentsReal.trans hBudgets.2, F, hF.trans hBudgets.1, hCover, ?_⟩
  intro c e hce hSub
  obtain ⟨P, hP, hError⟩ := hApprox c e hce hSub
  exact ⟨P, hP, fun z hz => (hError z hz).trans hTolerance⟩

/- Adapted from SecondMomentCommonCellRepresentation.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_common_deleted_cell_representation
    {V : ℝ}
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1)
    {C₀ ε δ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hδ : 0 < δ)
    (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 1 / 4) :
    ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∃ m₀ : ℕ+,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure β cut n) ≤ p) →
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
  obtain ⟨p, hp, hBlocks⟩ := stage_rare_block_budgets (V := V) β hβ hCut hC₀ hη₀ hη₁
  refine ⟨cut, p, hCut, hp, ?_⟩
  intro N₀
  obtain ⟨n₀, hn₀, hBudgetBlock⟩ := hBlocks N₀
  let m₀ : ℕ+ := ⟨n₀, zero_lt_one.trans_le hn₀⟩
  let d := geometricBlockLength (m₀ : ℕ)
  have hd (k : ℕ) : n₀ ≤ d k := geometricBlockLength_lower n₀ k
  refine ⟨m₀, ?_⟩
  intro ν _ hν Q hCouple hPrefix
  letI : IsProbabilityMeasure Q := hCouple.1
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hBlockBudget := hBudgetBlock ν hν Q hCouple hPrefix (ι := ℕ)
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

end KacChapterSeven
