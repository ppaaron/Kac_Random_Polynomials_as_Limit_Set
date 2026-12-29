import KacSecondMomentLimitSet.PiecewisePolynomialCells
import KacSecondMomentLimitSet.UnitCellRootAssembly
import KacSecondMomentLimitSet.DeletedUnitCellNeighbours
import KacFiniteMomentLimitSet.FilteredComplexJetRepresentation
import KacFiniteMomentLimitSet.MeasurableAeException
import KacLimitSet2611.GaussianZeroIntervals

set_option autoImplicit false

open Polynomial MeasureTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem gaussian_piecewise_polynomial_interval_comparison (q : ℕ) {A ζ D ρ : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 1000) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ (N : ℕ) (a T : ℝ), 2 ≤ a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 384 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E, ∀ X : ℂ → ℂ,
          (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z) →
          {u | u ∈ Icc a (a + (N : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite →
          ∀ G : Set ℝ, IsCompact G → G ⊆ Icc a (a + (N : ℝ)) → (connectedComponentsOfSet G).Finite →
          ∀ (M : ℕ) (F : Finset (Fin M)),
            (∀ x ∈ Icc a (a + (N : ℝ)), x ∉ G → ∃ j ∈ F,
              x ∈ Icc (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) →
            (∀ c e : ℝ, c ≤ e → Icc c e ⊆ G → ∃ P : ℝ[X], P.natDegree ≤ q ∧
              ∀ z ∈ closedRealTube c e ρ,
                ‖X z - gaussianComplexSechSeries sample z - complexPolynomialSechProfile P z‖ ≤ η) →
            ∃ Z : Finset (Fin N),
              (Z.card : ℝ) ≤ ζ * T + C * ((connectedComponentsOfSet G).ncard : ℝ) + 3 * F.card ∧
              {u | u ∈ Icc a (a + (N : ℝ)) ∧ (X (u : ℂ)).re = 0}.ncard ≤
                gaussianIntervalZeroCount a (a + (N : ℝ)) sample + 1 +
                  ∑ i ∈ Z, {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard := by
  classical
  obtain ⟨η, C, hη, hC, hComparison⟩ := gaussian_fixed_degree_polynomial_cell_comparison q hA hζ hD hρ hρsmall
  refine ⟨η, C, hη, hC, ?_⟩
  intro N a T ha hT hN
  have hPath : ∀ᵐ sample ∂gaussianCoefficientMeasure,
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ (gaussianComplexSechSeries sample) z) ∧
      (∀ u : ℝ, gaussianComplexSechSeries sample (u : ℂ) = (gaussianRegularProcess u sample : ℂ)) ∧
      (∀ i : ℕ, gaussianRegularProcess (a + (i : ℝ)) sample ≠ 0) := by
    filter_upwards [gaussianComplexSechSeries_analytic_ae, gaussianComplexSechSeries_real_agreement_ae,
      ae_all_iff.mpr (fun i : ℕ => gaussianRegularProcess_ne_zero_ae (a + (i : ℝ)))] with sample h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨E₀, hE₀, hNull, hPathGood⟩ := measurable_exception_of_ae hPath
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  obtain ⟨E₁, hE₁, hP₁, hGood⟩ := hComparison N a T ha hT hN
  refine ⟨E₀ ∪ E₁, hE₀.union hE₁, ?_, ?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add (le_of_eq hNullReal) hP₁).trans_eq (by ring))
  · intro sample hSample X hX hXFinite G hCompact hInside hFinite M F hDeleted hPiece
    have hNo₀ : sample ∉ E₀ := fun h => hSample (Or.inl h)
    have hNo₁ : sample ∉ E₁ := fun h => hSample (Or.inr h)
    have hPathSample := hPathGood sample hNo₀
    obtain ⟨B, hB, hPolynomial⟩ := hGood sample hNo₁
    obtain ⟨Fprof, hFprof, hCells⟩ := piecewise_polynomial_cell_comparison q N a ρ η C ha hρsmall
      sample X B hX hPathSample.1 hPathSample.2.1 hPolynomial G hCompact hInside hFinite hPiece
    obtain ⟨Fdel, hFdel, hInsideCells⟩ := deleted_unit_cell_neighbour_cover a N M F G hDeleted
    let Z := (B ∪ Fprof) ∪ Fdel
    have hZCard : (Z.card : ℝ) ≤ ζ * T + C * ((connectedComponentsOfSet G).ncard : ℝ) + 3 * F.card := by
      have h₀ : ((B ∪ Fprof).card : ℝ) ≤ (B.card : ℝ) + Fprof.card := by exact_mod_cast card_union_le B Fprof
      have h₁ : (Z.card : ℝ) ≤ ((B ∪ Fprof).card : ℝ) + Fdel.card := by exact_mod_cast card_union_le (B ∪ Fprof) Fdel
      have h₂ : (Fdel.card : ℝ) ≤ 3 * F.card := by exact_mod_cast hFdel
      linarith only [h₀, h₁, h₂, hB, hFprof]
    refine ⟨Z, hZCard, ?_⟩
    have hGaussianFinite := gaussianRegularProcess_compact_zeros_finite sample (Icc a (a + (N : ℝ))) isCompact_Icc
    exact unit_cell_root_count_assembly (fun u => (X (u : ℂ)).re) (fun u => gaussianRegularProcess u sample) a N Z
      hXFinite hGaussianFinite (fun i => hPathSample.2.2 i.val)
      (fun i hi => hCells i (fun h => hi (mem_union_left Fdel h))
        (hInsideCells i (fun h => hi (mem_union_right (B ∪ Fprof) h))))

end KacSecondMomentLimitSet
