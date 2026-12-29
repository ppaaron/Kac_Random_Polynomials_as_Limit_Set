import KacSecondMomentLimitSet.AmplitudeBudget
import KacLimitSet2611.KacPrefixReversal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def rowAmplitudeBudget (L : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), amplitudeCost L i (KacLimitSet2611.reverseCoefficientPrefix n ξ i)

theorem reversed_amplitude_exponential_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (n : ℕ) :
    Integrable (fun ξ => Real.exp (rowAmplitudeBudget L n ξ))
        (KacLimitSet2611.iidCoefficientMeasure ν) ∧
      mgf (rowAmplitudeBudget L n) (KacLimitSet2611.iidCoefficientMeasure ν) 1 ≤
        Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν)) := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let f (ξ : ℕ → ℝ) := Real.exp (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i))
  have h := finite_second_moment_amplitude_budget hL hM (n + 1)
  have hm : Measurable f := by
    apply Measurable.exp
    exact Finset.measurable_sum _ (fun i _ => (measurable_amplitudeCost L i).comp (measurable_pi_apply i))
  have hMP := KacLimitSet2611.measurePreserving_reverseCoefficientPrefix ν n
  have hI : Integrable f (P.map (KacLimitSet2611.reverseCoefficientPrefix n)) := by
    rw [hMP.map_eq]
    exact h.1
  have hLaw : HasLaw (KacLimitSet2611.reverseCoefficientPrefix n) P P :=
    ⟨hMP.measurable.aemeasurable, hMP.map_eq⟩
  refine ⟨hI.comp_measurable hMP.measurable, ?_⟩
  change (∫ ξ, Real.exp (1 * rowAmplitudeBudget L n ξ) ∂P) ≤ _
  simp only [one_mul]
  calc
    _ = ∫ ξ, f ξ ∂P := hLaw.integral_comp hm.aestronglyMeasurable
    _ ≤ _ := h.2

theorem finite_block_amplitude_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (S : Finset ℕ) (t : ℝ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | ∃ n ∈ S, t ≤ rowAmplitudeBudget L n ξ} ≤
      (S.card : ℝ) * Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν)) * Real.exp (-t) := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let C := Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν))
  have he : {ξ | ∃ n ∈ S, t ≤ rowAmplitudeBudget L n ξ} =
      ⋃ n : S, {ξ | t ≤ rowAmplitudeBudget L n ξ} := by ext ξ; simp
  rw [he]
  calc
    _ ≤ ∑ n : S, P.real {ξ | t ≤ rowAmplitudeBudget L n ξ} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _n : S, C * Real.exp (-t) := by
      apply Finset.sum_le_sum
      intro n _hn
      have h := reversed_amplitude_exponential_budget hL hM n
      have hI : Integrable (fun ξ => Real.exp (1 * rowAmplitudeBudget L n ξ)) P := by
        simpa only [one_mul] using h.1
      have htail := measure_ge_le_exp_mul_mgf (X := rowAmplitudeBudget L n) t (by norm_num : (0 : ℝ) ≤ 1) hI
      simp only [neg_one_mul] at htail
      exact htail.trans (by nlinarith only [h.2, Real.exp_pos (-t)])
    _ = _ := by simp [C, mul_assoc]

theorem block_amplitude_budget_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L D : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) (hD : 0 < D) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ K : ℕ, 0 < K →
      (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | ∃ n ∈ Finset.Ico K (2 * K), B * Real.log (K : ℝ) ≤ rowAmplitudeBudget L n ξ} ≤
          C * Real.exp (-D * Real.log (K : ℝ)) := by
  let B := D + 1
  let C := Real.exp ((2 * Real.exp 1 / L ^ 2) * (∫ x : ℝ, x ^ 2 ∂ν))
  refine ⟨B, C, by dsimp only [B]; linarith, Real.exp_pos _, ?_⟩
  intro K hK
  have hcard : (Finset.Ico K (2 * K)).card = K := by rw [Nat.card_Ico]; omega
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  refine (finite_block_amplitude_tail hL hM (Finset.Ico K (2 * K)) (B * Real.log (K : ℝ))).trans_eq ?_
  rw [hcard]
  change (K : ℝ) * C * Real.exp (-(B * Real.log (K : ℝ))) = C * Real.exp (-D * Real.log (K : ℝ))
  calc
    _ = (C * Real.exp (Real.log (K : ℝ))) * Real.exp (-(B * Real.log (K : ℝ))) := by
      rw [Real.exp_log hKpos]; ring
    _ = C * (Real.exp (Real.log (K : ℝ)) * Real.exp (-(B * Real.log (K : ℝ)))) := by ring
    _ = C * Real.exp (Real.log (K : ℝ) + (-(B * Real.log (K : ℝ)))) :=
      congrArg (fun z : ℝ => C * z) (Real.exp_add _ _).symm
    _ = _ := congrArg (fun z : ℝ => C * Real.exp z) (by dsimp only [B]; ring)

theorem ae_dyadic_amplitude_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℝ}
    (hL : 0 < L) (hM : FiniteSecondMoment ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
        rowAmplitudeBudget L n ξ < B * Real.log ((2 ^ b : ℕ) : ℝ) := by
  obtain ⟨B, C, hB, _hC, htail⟩ := block_amplitude_budget_tail hL hM zero_lt_one
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let E (b : ℕ) := {ξ | ∃ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
    B * Real.log ((2 ^ b : ℕ) : ℝ) ≤ rowAmplitudeBudget L n ξ}
  have hBound (b : ℕ) : P.real (E b) ≤ C * (1 / 2 : ℝ) ^ b := by
    have h := htail (2 ^ b) (pow_pos (by norm_num : 0 < (2 : ℕ)) b)
    have he : Real.exp (-(1 : ℝ) * Real.log ((2 ^ b : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ b := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log (by positivity), Nat.cast_pow, ← inv_pow]
      norm_num
    simpa only [he] using h
  have hs : Summable (fun b => P.real (E b)) :=
    ((summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left C).of_nonneg_of_le
      (fun _ => measureReal_nonneg) hBound
  refine ⟨B, hB, ?_⟩
  filter_upwards [KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hs] with ξ hξ
  filter_upwards [hξ] with b hb n hn
  exact lt_of_not_ge (fun h => hb ⟨n, hn, h⟩)

end KacSecondMomentLimitSet
