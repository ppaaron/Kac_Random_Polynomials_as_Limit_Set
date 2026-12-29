import KacSecondMomentLimitSet.SecondMomentShortUnitCells
import KacSecondMomentLimitSet.CoreUnitAnnulusScales
import KacFiniteMomentLimitSet.MeasurableAeException

set_option autoImplicit false

open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

theorem second_moment_core_short_cell_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
      ∀ (N n : ℕ) (a : ℝ) (σ : Bool), (N : ℝ) ≤ A * T → Real.exp T ≤ (n : ℝ) →
        3 * Real.log T ≤ a → a + (N : ℝ) ≤ gaussianCoreRight T →
        (iidCoefficientMeasure ν).real
          {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
            ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
              (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)} ≤
          K * Real.exp (-(D * T)) := by
  obtain ⟨K, hK, δ, hδ, t₀, ht₀, T₁, _hT₁, hTail⟩ :=
    second_moment_short_unit_cell_set_tail hM hMean hSecond α hα hA hρ hD
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [core_unit_annulus_rows_admissible hρ ht₀, eventually_ge_atTop T₁]
    with T hScales hT
  intro N n a σ hN hn ha hRight
  have hAll := hScales.2 N n a σ hn ha hRight
  exact hTail N n T a σ hT hN (hScales.1.trans ha)
    (fun s hs => (hAll s hs).1) (fun s hs => (hAll s hs).2.1) (fun s hs => (hAll s hs).2.2)

theorem second_moment_core_cell_mass_control
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1)
    {A ρ D : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ K > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
      ∀ (N n : ℕ) (a : ℝ) (σ : Bool), (N : ℝ) ≤ A * T → Real.exp T ≤ (n : ℝ) →
        3 * Real.log T ≤ a → a + (N : ℝ) ≤ gaussianCoreRight T →
        ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤ K * Real.exp (-(D * T)) ∧
          ∀ ξ ∉ E, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T →
            (∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
              (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)) ≤ ρ * T := by
  obtain ⟨K, hK, δ, hδ, hTail⟩ := second_moment_core_short_cell_tail hM hMean hSecond α hα hA hρ hD
  refine ⟨K, hK, δ, hδ, ?_⟩
  filter_upwards [hTail] with T hTail
  intro N n a σ hN hn ha hRight
  let Bad : Set (ℕ → ℝ) := {ξ | ∃ B : Finset (Fin N), (B.card : ℝ) ≤ δ * T ∧
    ρ * T ≤ ∑ i ∈ B, (realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
      (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1))) : ℝ)}
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset (iidCoefficientMeasure ν) Bad
  have hProb : (iidCoefficientMeasure ν).real E ≤ K * Real.exp (-(D * T)) := by
    change ((iidCoefficientMeasure ν) E).toReal ≤ _
    rw [hMeasure]
    exact hTail N n a σ hN hn ha hRight
  refine ⟨E, hMeas, hProb, ?_⟩
  intro ξ hξ B hB
  exact (lt_of_not_ge (fun h => hξ (hSub ⟨B, hB, h⟩))).le

end KacSecondMomentLimitSet
