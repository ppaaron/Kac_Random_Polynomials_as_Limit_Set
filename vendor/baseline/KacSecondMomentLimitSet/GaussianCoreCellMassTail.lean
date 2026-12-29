import KacSecondMomentLimitSet.GaussianLocalPolynomialLower
import KacSecondMomentLimitSet.ProbabilityFromEventualInclusion
import KacSecondMomentLimitSet.SecondMomentCoreCellTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem gaussian_core_short_cell_mass_tail {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ (N : ℕ) (a : ℝ) (σ : ℝ),
      |σ| = 1 → (N : ℝ) ≤ A * T → 3 * Real.log T ≤ a → a + (N : ℝ) ≤ gaussianCoreRight T →
      gaussianCoefficientMeasure.real
        {g | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
          ρ * T ≤ ∑ i ∈ B, (gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1)
            (signedKacCoefficients σ g) : ℝ)} ≤ K * Real.exp (-(D * T)) := by
  have hSecond : FiniteSecondMoment (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  obtain ⟨K, hK, δ, hδ, hTail⟩ := second_moment_core_short_cell_tail hSecond
    integral_id_gaussianReal integral_standardGaussian_sq
    (fun b j => (rowSign b) ^ j) (fun b j => by rw [abs_pow, rowSign_abs, one_pow]) hA hρ hD
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [hTail] with T hTail
  intro N a σ hσ hN ha hRight
  obtain ⟨sign, hSign⟩ := exists_rowSign hσ
  let P := gaussianCoefficientMeasure
  let E : Set (ℕ → ℝ) := {g | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
    ρ * T ≤ ∑ i ∈ B, (gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1)
      (signedKacCoefficients σ g) : ℝ)}
  let F (n : ℕ) : Set (ℕ → ℝ) := {g | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
    ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (signedKacCoefficients σ g) n)
      (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)}
  have hLower : ∀ᵐ g ∂ P, ∀ i : Fin N, ∀ᶠ n : ℕ in atTop,
      gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) (signedKacCoefficients σ g) ≤
        realRootCount (kacPolynomial (signedKacCoefficients σ g) n)
          (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) := by
    exact ae_all_iff.mpr (fun i => (signedKacCoefficients_measurePreserving hσ).quasiMeasurePreserving.ae
      (gaussian_local_polynomial_lower_ae (by linarith : a + (i.val : ℝ) < a + (i.val : ℝ) + 1)))
  have hInclude : ∀ᵐ g ∂P, g ∈ E → ∀ᶠ n : ℕ in atTop, g ∈ F n := by
    filter_upwards [hLower] with g hg hIn
    obtain ⟨B, hB, hMass⟩ := hIn
    have hAll : ∀ᶠ n : ℕ in atTop, ∀ i : Fin N,
        gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) (signedKacCoefficients σ g) ≤
          realRootCount (kacPolynomial (signedKacCoefficients σ g) n)
            (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) := by
      simpa only [Finset.mem_univ, true_implies] using (Finset.eventually_all univ).mpr (fun i _ => hg i)
    filter_upwards [hAll] with n hn
    exact ⟨B, hB, hMass.trans (Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (hn i)))⟩
  apply measureReal_le_of_ae_eventually_included E F (by positivity) hInclude
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.exp T))] with n hn
  have hh := hTail N n a sign hN hn ha hRight
  simpa only [hSign, signedKacCoefficients] using hh

theorem gaussian_core_short_cell_mass_control {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ (N : ℕ) (a : ℝ) (σ : ℝ),
      |σ| = 1 → (N : ℝ) ≤ A * T → 3 * Real.log T ≤ a → a + (N : ℝ) ≤ gaussianCoreRight T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ K * Real.exp (-(D * T)) ∧
        ∀ g ∉ E, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T →
          (∑ i ∈ B, (gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1)
            (signedKacCoefficients σ g) : ℝ)) ≤ ρ * T := by
  obtain ⟨K, hK, δ, hδ, hTail⟩ := gaussian_core_short_cell_mass_tail hA hρ hD
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [hTail] with T hTail
  intro N a σ hσ hN ha hRight
  let Bad : Set (ℕ → ℝ) := {g | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
    ρ * T ≤ ∑ i ∈ B, (gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1)
      (signedKacCoefficients σ g) : ℝ)}
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset gaussianCoefficientMeasure Bad
  have hProb : gaussianCoefficientMeasure.real E ≤ K * Real.exp (-(D * T)) := by
    change (gaussianCoefficientMeasure E).toReal ≤ _
    rw [hMeasure]
    exact hTail N a σ hσ hN ha hRight
  exact ⟨E, hMeas, hProb, fun g hg B hB => (lt_of_not_ge (fun h => hg (hSub ⟨B, hB, h⟩))).le⟩

end KacSecondMomentLimitSet
