import KacFiniteMomentLimitSet.GaussianDegreeUniformTail
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.CommonPathCouplings
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem eventually_gaussian_dyadic_array_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      2 * Real.exp T * Real.exp (-(1 + δ) * T) ≤ Real.exp (-(δ / 2) * T) := by
  have hTop : Tendsto (fun T : ℝ => (δ / 2) * T) atTop atTop :=
    tendsto_id.const_mul_atTop (half_pos hδ)
  filter_upwards [(Real.tendsto_exp_atTop.comp hTop).eventually (eventually_ge_atTop (2 : ℝ))]
    with T hTwo
  calc
    _ = 2 * Real.exp (-δ * T) := by
      rw [mul_assoc, ← Real.exp_add, show T + -(1 + δ) * T = -δ * T by ring]
    _ ≤ Real.exp ((δ / 2) * T) * Real.exp (-δ * T) :=
      mul_le_mul_of_nonneg_right hTwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem gaussian_dyadic_array_ae_eventually_full_count_upper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℤ → ℝ) (hG : ∀ b, MeasurePreserving (G b) P gaussianBilateralMeasure)
    {c : ℝ} (hc : kacCriticalLevel < c) :
    ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, n < 2 * 2 ^ b →
      (gaussianDegreeIntervalZeroCount n (-dyadicLogScale b / 2) (dyadicLogScale b / 2)
        (G b sample) : ℝ) ≤ c * dyadicLogScale b := by
  classical
  obtain ⟨δ, hδ, hTail⟩ := gaussian_degree_full_interval_exponential_tail hc
  let Q (b : ℕ) (sample : Ω) : Prop := ∀ n : ℕ, n < 2 * 2 ^ b →
    (gaussianDegreeIntervalZeroCount n (-dyadicLogScale b / 2) (dyadicLogScale b / 2)
      (G b sample) : ℝ) ≤ c * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set Ω,
      P.real E ≤ Real.exp (-(δ / 2) * dyadicLogScale b) ∧ ∀ sample ∉ E, Q b sample := by
    filter_upwards [dyadicLogScale_tendsto.eventually hTail,
      dyadicLogScale_tendsto.eventually (eventually_gaussian_dyadic_array_budget hδ)] with b hb hBudget
    let F (i : Fin (2 * 2 ^ b)) : Set (ℤ → ℝ) := {g | c * dyadicLogScale b ≤
      (gaussianDegreeIntervalZeroCount i.val (-dyadicLogScale b / 2) (dyadicLogScale b / 2) g : ℝ)}
    let E (i : Fin (2 * 2 ^ b)) : Set Ω := G b ⁻¹' F i
    refine ⟨⋃ i, E i, ?_, ?_⟩
    · calc
        _ ≤ ∑ i, P.real (E i) := measureReal_iUnion_fintype_le E
        _ ≤ ∑ _i : Fin (2 * 2 ^ b), Real.exp (-(1 + δ) * dyadicLogScale b) :=
          Finset.sum_le_sum (fun i _ =>
            (measureReal_preimage_le_of_preserving (hG b) (F i)).trans (hb i.val))
        _ = 2 * Real.exp (dyadicLogScale b) * Real.exp (-(1 + δ) * dyadicLogScale b) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat, dyadicLogScale_exp]
        _ ≤ _ := hBudget
    · intro sample hOutside n hn
      have hNot : sample ∉ E ⟨n, hn⟩ := fun h => hOutside (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, h⟩)
      have hLt : (gaussianDegreeIntervalZeroCount n (-dyadicLogScale b / 2) (dyadicLogScale b / 2)
          (G b sample) : ℝ) < c * dyadicLogScale b := lt_of_not_ge hNot
      exact hLt.le
  exact ae_eventually_of_eventually_summable_exceptions Q
    (fun b => Real.exp (-(δ / 2) * dyadicLogScale b))
    (summable_dyadicLogScale_exp (half_pos hδ)) hExceptions

end KacFiniteMomentLimitSet
