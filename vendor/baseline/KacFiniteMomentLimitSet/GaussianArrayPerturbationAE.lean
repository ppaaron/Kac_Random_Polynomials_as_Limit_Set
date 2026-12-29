import KacFiniteMomentLimitSet.GaussianSmallAnalyticComparison
import KacFiniteMomentLimitSet.GaussianSignedBackwardCounts
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions
import KacFiniteMomentLimitSet.DyadicAnalyticScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 2200000 in
theorem gaussian_array_small_analytic_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℤ → ℝ) (hG : ∀ b, MeasurePreserving (G b) P gaussianBilateralMeasure)
    (a r : ℕ → ℝ)
    (hGeometry : ∀ᶠ b : ℕ in atTop, 2 ≤ a b ∧ a b ≤ r b ∧ r b - a b ≤ dyadicLogScale b)
    {κ c ρ ε : ℝ} (hκ : 3 / 4 < κ) (hκ₁ : κ < 1)
    (hc : 0 < c) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop, ∀ n < 2 * 2 ^ b, ∀ σ : ℝ, |σ| = 1 →
      ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube (a b) (r b) ρ) →
      (∀ z ∈ closedRealTube (a b) (r b) ρ, ‖H z‖ ≤ Real.exp (-c * dyadicLogScale b ^ κ)) →
      (∀ u ∈ Icc (a b) (r b), (H (u : ℂ)).im = 0) →
      {u | u ∈ Icc (a b) (r b) ∧
        gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ (G b ω)) + (H (u : ℂ)).re = 0}.Finite ∧
      |({u | u ∈ Icc (a b) (r b) ∧
        gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ (G b ω)) = 0}.ncard : ℝ) -
        ({u | u ∈ Icc (a b) (r b) ∧
          gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ (G b ω)) + (H (u : ℂ)).re = 0}.ncard : ℝ)| ≤
          ε * dyadicLogScale b := by
  classical
  let Q (b : ℕ) (ω : Ω) := ∀ n < 2 * 2 ^ b, ∀ σ : ℝ, |σ| = 1 →
    ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube (a b) (r b) ρ) →
    (∀ z ∈ closedRealTube (a b) (r b) ρ, ‖H z‖ ≤ Real.exp (-c * dyadicLogScale b ^ κ)) →
    (∀ u ∈ Icc (a b) (r b), (H (u : ℂ)).im = 0) →
    {u | u ∈ Icc (a b) (r b) ∧
      gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ (G b ω)) + (H (u : ℂ)).re = 0}.Finite ∧
    |({u | u ∈ Icc (a b) (r b) ∧
      gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ (G b ω)) = 0}.ncard : ℝ) -
      ({u | u ∈ Icc (a b) (r b) ∧
        gaussianRegularProcess u (gaussianSignedBackwardCoefficients n σ (G b ω)) + (H (u : ℂ)).re = 0}.ncard : ℝ)| ≤
        ε * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ B : Set Ω,
      P.real B ≤ 20 * Real.exp (-2 * dyadicLogScale b) ∧ ∀ ω ∉ B, Q b ω := by
    filter_upwards [hGeometry, dyadicLogScale_tendsto.eventually
      (gaussian_small_analytic_comparison hκ hκ₁ hε hc hρ 3)] with b hGeometry hTail
    obtain ⟨E, hE, hProb, hCompare⟩ := hTail (a b) (r b) hGeometry.1 hGeometry.2.1 hGeometry.2.2
    let B (v : Fin (2 * 2 ^ b) × Bool) : Set Ω :=
      {ω | gaussianSignedBackwardCoefficients v.1.val (rowSign v.2) (G b ω) ∈ E}
    have hEach (v : Fin (2 * 2 ^ b) × Bool) : P.real (B v) ≤ 5 * Real.exp (-(3 * dyadicLogScale b)) := by
      have hLaw := (gaussianSignedBackwardCoefficients_preserving v.1.val (rowSign_abs v.2)).comp (hG b)
      exact (measureReal_preimage_le_of_preserving hLaw E).trans (by simpa only [neg_mul] using hProb)
    refine ⟨⋃ v, B v, ?_, ?_⟩
    · calc
        _ ≤ ∑ v, P.real (B v) := measureReal_iUnion_fintype_le B
        _ ≤ ∑ _v : Fin (2 * 2 ^ b) × Bool, 5 * Real.exp (-(3 * dyadicLogScale b)) :=
          Finset.sum_le_sum (fun v _ => hEach v)
        _ = 20 * Real.exp (-2 * dyadicLogScale b) := by
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          rw [← dyadicLogScale_exp]
          calc
            _ = 20 * (Real.exp (dyadicLogScale b) * Real.exp (-(3 * dyadicLogScale b))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · intro ω hOutside n hn σ hσ H hH hBound hReal
      obtain ⟨s, rfl⟩ := exists_rowSign hσ
      have hNot : gaussianSignedBackwardCoefficients n (rowSign s) (G b ω) ∉ E := by
        intro h
        exact hOutside (Set.mem_iUnion.mpr ⟨(⟨n, hn⟩, s), h⟩)
      exact hCompare _ hNot H hH hBound hReal
  exact ae_eventually_of_eventually_summable_exceptions Q _
    ((summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 2)).mul_left 20) hExceptions

end KacFiniteMomentLimitSet
