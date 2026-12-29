import KacFiniteMomentLimitSet.GaussianSublinearWindowTail
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.CommonPathCouplings

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem gaussian_sublinear_window_one_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℤ → ℝ) (hG : ∀ j, MeasurePreserving (G j) P gaussianBilateralMeasure)
    (a b : ℕ → ℝ) (hLength : Tendsto (fun j => b j - a j) atTop atTop)
    (hRatio : Tendsto (fun j => (b j - a j) / dyadicLogScale j) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ ρ > 0, ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, n < 2 * 2 ^ j →
      (gaussianDegreeIntervalZeroCount n (a j) (b j) (G j ω) : ℝ) ≤ ρ * dyadicLogScale j := by
  classical
  have hEach (ρ : ℝ) (hρ : 0 < ρ) : ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, n < 2 * 2 ^ j →
      (gaussianDegreeIntervalZeroCount n (a j) (b j) (G j ω) : ℝ) ≤ ρ * dyadicLogScale j := by
    let Q (j : ℕ) (ω : Ω) := ∀ n : ℕ, n < 2 * 2 ^ j →
      (gaussianDegreeIntervalZeroCount n (a j) (b j) (G j ω) : ℝ) ≤ ρ * dyadicLogScale j
    have hExceptions : ∀ᶠ j : ℕ in atTop, ∃ E : Set Ω,
        P.real E ≤ 2 * Real.exp (-2 * dyadicLogScale j) ∧ ∀ ω ∉ E, Q j ω := by
      filter_upwards [gaussian_sublinear_window_tail a b hLength hRatio hρ
        (by norm_num : (0 : ℝ) < 3)] with j hj
      let F (n : Fin (2 * 2 ^ j)) : Set (ℤ → ℝ) := {g | ρ * dyadicLogScale j ≤
        (gaussianDegreeIntervalZeroCount n.val (a j) (b j) g : ℝ)}
      let E (n : Fin (2 * 2 ^ j)) : Set Ω := G j ⁻¹' F n
      refine ⟨⋃ n, E n, ?_, ?_⟩
      · calc
          _ ≤ ∑ n, P.real (E n) := measureReal_iUnion_fintype_le E
          _ ≤ ∑ _n : Fin (2 * 2 ^ j), Real.exp (-(3 * dyadicLogScale j)) :=
            Finset.sum_le_sum (fun n _ =>
              (measureReal_preimage_le_of_preserving (hG j) (F n)).trans (hj n.val))
          _ = 2 * Real.exp (-2 * dyadicLogScale j) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]
            rw [← dyadicLogScale_exp]
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
      · intro ω hOutside n hn
        apply (lt_of_not_ge ?_).le
        intro hCount
        exact hOutside (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hCount⟩)
    exact ae_eventually_of_eventually_summable_exceptions Q _
      ((summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 2)).mul_left 2) hExceptions
  have hAll := ae_all_iff.mpr (fun k : ℕ => hEach (1 / ((k : ℝ) + 1)) (by positivity))
  filter_upwards [hAll] with ω hω
  intro ρ hρ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  filter_upwards [hω k, dyadicLogScale_tendsto.eventually (eventually_ge_atTop (0 : ℝ))] with j hj hT
  intro n hn
  exact (hj n hn).trans (mul_le_mul_of_nonneg_right hk.le hT)

end KacFiniteMomentLimitSet
