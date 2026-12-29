import KacFiniteMomentLimitSet.GaussianCoefficientWindowTail
import KacFiniteMomentLimitSet.GaussianCoreStatistic
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem gaussian_signed_sublinear_window_one_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℤ → ℝ) (hG : ∀ j, MeasurePreserving (G j) P gaussianBilateralMeasure)
    (a r : ℕ → ℝ) (hLength : Tendsto (fun j => r j - a j) atTop atTop)
    (hRatio : Tendsto (fun j => (r j - a j) / dyadicLogScale j) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ ρ > 0, ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, n < 2 * 2 ^ j →
      gaussianSignedCoreCount (a j) (r j) n (G j ω) ≤ ρ * dyadicLogScale j := by
  classical
  have hEach (ρ : ℝ) (hρ : 0 < ρ) : ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, n < 2 * 2 ^ j →
      gaussianSignedCoreCount (a j) (r j) n (G j ω) ≤ ρ * dyadicLogScale j := by
    let Q (j : ℕ) (ω : Ω) := ∀ n : ℕ, n < 2 * 2 ^ j →
      gaussianSignedCoreCount (a j) (r j) n (G j ω) ≤ ρ * dyadicLogScale j
    have hExceptions : ∀ᶠ j : ℕ in atTop, ∃ B : Set Ω,
        P.real B ≤ 4 * Real.exp (-2 * dyadicLogScale j) ∧ ∀ ω ∉ B, Q j ω := by
      filter_upwards [gaussian_coefficient_sublinear_window_tail a r hLength hRatio (half_pos hρ)
        (by norm_num : (0 : ℝ) < 3)] with j hj
      let E : Set (ℕ → ℝ) := {g | (ρ / 2) * dyadicLogScale j ≤ (gaussianIntervalZeroCount (a j) (r j) g : ℝ)}
      let B (v : Fin (2 * 2 ^ j) × Bool) : Set Ω :=
        {ω | gaussianSignedBackwardCoefficients v.1.val (rowSign v.2) (G j ω) ∈ E}
      have hBound (v : Fin (2 * 2 ^ j) × Bool) : P.real (B v) ≤ Real.exp (-(3 * dyadicLogScale j)) :=
        (measureReal_preimage_le_of_preserving
          ((gaussianSignedBackwardCoefficients_preserving v.1.val (rowSign_abs v.2)).comp (hG j)) E).trans hj
      refine ⟨⋃ v, B v, ?_, ?_⟩
      · calc
          _ ≤ ∑ v, P.real (B v) := measureReal_iUnion_fintype_le B
          _ ≤ ∑ _v : Fin (2 * 2 ^ j) × Bool, Real.exp (-(3 * dyadicLogScale j)) :=
            Finset.sum_le_sum (fun v _ => hBound v)
          _ = 4 * Real.exp (-2 * dyadicLogScale j) := by
            simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
            rw [← dyadicLogScale_exp]
            calc
              _ = 4 * (Real.exp (dyadicLogScale j) * Real.exp (-(3 * dyadicLogScale j))) := by ring
              _ = _ := by rw [← Real.exp_add]; congr 2; ring
      · intro ω hOutside n hn
        have hSmall (σ : ℝ) (hσ : |σ| = 1) :
            (gaussianIntervalZeroCount (a j) (r j) (gaussianSignedBackwardCoefficients n σ (G j ω)) : ℝ) ≤
              (ρ / 2) * dyadicLogScale j := by
          obtain ⟨s, rfl⟩ := exists_rowSign hσ
          apply (lt_of_not_ge ?_).le
          intro h
          exact hOutside (Set.mem_iUnion.mpr ⟨(⟨n, hn⟩, s), h⟩)
        have hPos := hSmall 1 (by norm_num)
        have hNeg := hSmall (-1) (by norm_num)
        dsimp only [gaussianSignedCoreCount]
        linarith only [hPos, hNeg]
    exact ae_eventually_of_eventually_summable_exceptions Q _
      ((summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 2)).mul_left 4) hExceptions
  have hAll := ae_all_iff.mpr (fun k : ℕ => hEach (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [hAll] with ω hω
  intro ρ hρ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  filter_upwards [hω k, dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with j hj hT
  intro n hn
  exact (hj n hn).trans (mul_le_mul_of_nonneg_right hk.le hT)

end KacFiniteMomentLimitSet
