import KacFiniteMomentLimitSet.IndependentCountableSelection
import KacFiniteMomentLimitSet.SparseComparisonDiagonal

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem random_support_sparse_gaussian_comparison
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace (Finset ℕ)] [MeasurableSingletonClass (Finset ℕ)]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {κ c₀ ρ ε D T a b : ℝ}
    (hAt : ∀ k ≤ K, SparseGaussianUpperAt k κ c₀ ρ ε D T)
    (ha : 2 ≤ a) (hab : a ≤ b) (hLength : b - a ≤ T)
    (support : Ω → Finset ℕ) (hSupport : Measurable support)
    (Y : Ω → ℕ → ℝ) (hY : MeasurePreserving Y P gaussianCoefficientMeasure)
    (hInd : IndepFun support Y P) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ 8 * Real.exp (-D * T) ∧
      ∀ sample ∉ E, (support sample).card ≤ K →
      ∀ c : Fin (support sample).card → ℝ, ∀ F H : ℂ → ℂ,
        (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
        (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
        AnalyticOnNhd ℂ H (closedRealTube a (b + 5) ρ) →
        (∀ z ∈ closedRealTube a (b + 5) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
        (∀ u ∈ Icc a (b + 5), (H (u : ℂ)).im = 0) →
        (∀ z, F z = gaussianComplexSechSeries (Y sample) z +
          sparseComplexTanhProfile c ((support sample).orderEmbOfFin rfl) z + H z) →
        {u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.Finite ∧
          ({u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
            ({u | u ∈ Icc a b ∧ gaussianRegularProcess u (Y sample) = 0}.ncard : ℝ) + ε * T := by
  classical
  let R (S : Finset ℕ) (E : Set (ℕ → ℝ)) : Prop :=
    ∀ g ∉ E, ∀ c : Fin S.card → ℝ, ∀ F H : ℂ → ℂ,
      (∀ u : ℝ, 0 < u → AnalyticAt ℂ F (u : ℂ)) →
      (∀ u : ℝ, 0 < u → (F (u : ℂ)).im = 0) →
      AnalyticOnNhd ℂ H (closedRealTube a (b + 5) ρ) →
      (∀ z ∈ closedRealTube a (b + 5) ρ, ‖H z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
      (∀ u ∈ Icc a (b + 5), (H (u : ℂ)).im = 0) →
      (∀ z, F z = gaussianComplexSechSeries g z + sparseComplexTanhProfile c (S.orderEmbOfFin rfl) z + H z) →
      {u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.Finite ∧
        ({u | u ∈ Icc a b ∧ (F (u : ℂ)).re = 0}.ncard : ℝ) ≤
          ({u | u ∈ Icc a b ∧ gaussianRegularProcess u g = 0}.ncard : ℝ) + ε * T
  have hFamily (S : Finset ℕ) : ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ 8 * Real.exp (-D * T) ∧ (S.card ≤ K → R S E) := by
    by_cases hS : S.card ≤ K
    · obtain ⟨E, hMeas, hProb, hCount⟩ := hAt S.card hS (S.orderEmbOfFin rfl) a b ha hab hLength
      exact ⟨E, hMeas, hProb, fun _ => hCount⟩
    · exact ⟨∅, MeasurableSet.empty, by simpa only [measureReal_empty] using (by positivity : 0 ≤ 8 * Real.exp (-D * T)),
        fun h => (hS h).elim⟩
  choose E hMeas hProb hUniform using hFamily
  have hSelected := independent_countable_selection_probability_le support hSupport Y hY hInd E hMeas
    (by positivity : 0 ≤ 8 * Real.exp (-D * T)) hProb
  refine ⟨{sample | Y sample ∈ E (support sample)}, hSelected.1, hSelected.2, ?_⟩
  intro sample hGood hCard
  exact hUniform (support sample) hCard (Y sample) hGood

end KacFiniteMomentLimitSet
