import KacFiniteMomentLimitSet.DyadicAnalyticScales
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.OutlierRows

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem dyadic_uniform_count_ae_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℕ → ℝ → ℝ) {ρ K : ℝ}
    (hTail : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, Real.exp T ≤ (n : ℝ) →
      P.real {ξ | ρ * T ≤ F ξ n T} ≤ K * Real.exp (-(2 * T))) :
    ∀ᵐ ξ ∂P, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      F ξ n (dyadicLogScale b) ≤ ρ * dyadicLogScale b := by
  classical
  let Q (b : ℕ) (ξ : Ω) := ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
    F ξ n (dyadicLogScale b) ≤ ρ * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set Ω,
      P.real E ≤ K * Real.exp (-dyadicLogScale b) ∧ ∀ ξ ∉ E, Q b ξ := by
    filter_upwards [dyadicLogScale_tendsto.eventually hTail] with b hb
    let S := Finset.Ico (2 ^ b) (2 * 2 ^ b)
    let E (n : S) : Set Ω := {ξ | ρ * dyadicLogScale b ≤ F ξ n.val (dyadicLogScale b)}
    have hEach (n : S) : P.real (E n) ≤ K * Real.exp (-(2 * dyadicLogScale b)) := by
      apply hb n.val
      rw [dyadicLogScale_exp]
      exact_mod_cast (Finset.mem_Ico.mp n.property).1
    refine ⟨⋃ n : S, E n, ?_, ?_⟩
    · calc
        _ ≤ ∑ n : S, P.real (E n) := measureReal_iUnion_fintype_le E
        _ ≤ ∑ _n : S, K * Real.exp (-(2 * dyadicLogScale b)) :=
          Finset.sum_le_sum (fun n _ => hEach n)
        _ = K * Real.exp (-dyadicLogScale b) := by
          have hCard : S.card = 2 ^ b := by dsimp only [S]; rw [Nat.card_Ico]; omega
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hCard, nsmul_eq_mul]
          rw [← dyadicLogScale_exp]
          calc
            _ = K * (Real.exp (dyadicLogScale b) * Real.exp (-(2 * dyadicLogScale b))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · intro ξ hξ n hn
      apply (lt_of_not_ge ?_).le
      intro hCount
      exact hξ (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hCount⟩)
  have hSum : Summable (fun b => K * Real.exp (-dyadicLogScale b)) := by
    simpa only [neg_one_mul] using
      (summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)).mul_left K
  exact ae_eventually_of_eventually_summable_exceptions Q _ hSum hExceptions

theorem dyadic_uniform_count_one_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℕ → ℝ → ℝ)
    (hAE : ∀ ρ > 0, ∀ᵐ ξ ∂P, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), F ξ n (dyadicLogScale b) ≤ ρ * dyadicLogScale b) :
    ∀ᵐ ξ ∂P, ∀ ρ > 0, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), F ξ n (dyadicLogScale b) ≤ ρ * dyadicLogScale b := by
  have h := ae_all_iff.mpr (fun k : ℕ => hAE (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [h] with ξ hξ
  intro ρ hρ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  filter_upwards [hξ k,
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with b hb hT
  intro n hn
  exact (hb n hn).trans (mul_le_mul_of_nonneg_right hk.le hT)

end KacFiniteMomentLimitSet
