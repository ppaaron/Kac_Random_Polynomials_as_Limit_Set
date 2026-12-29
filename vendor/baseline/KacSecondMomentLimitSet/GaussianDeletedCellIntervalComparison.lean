import KacSecondMomentLimitSet.GaussianOpenCellStability
import KacSecondMomentLimitSet.UnitCellTwoSidedAssembly
import KacSecondMomentLimitSet.CompressionTubeSides
import KacFiniteMomentLimitSet.FilteredComplexJetRepresentation
import KacFiniteMomentLimitSet.MeasurableAeException
import KacLimitSet2611.GaussianZeroIntervals

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem gaussian_deleted_cell_interval_comparison {A ζ D ρ : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 1000) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (a T : ℝ), 2 ≤ a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 256 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E, ∀ X : ℂ → ℂ,
          (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z) →
          {u | u ∈ Icc a (a + (N : ℝ)) ∧ (X (u : ℂ)).re = 0}.Finite →
          ∀ F : Finset (Fin N),
            (∀ i ∉ F, ∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ,
              ‖X z - gaussianComplexSechSeries sample z‖ ≤ η) →
            ∃ B : Finset (Fin N), (B.card : ℝ) ≤ ζ * T + F.card ∧
              |({u | u ∈ Icc a (a + (N : ℝ)) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ) -
                (gaussianIntervalZeroCount a (a + (N : ℝ)) sample : ℝ)| ≤
                  1 + (∑ i ∈ B, ({u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard : ℝ)) +
                    ∑ i ∈ B, (gaussianIntervalZeroCount (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) sample : ℝ) := by
  classical
  obtain ⟨η, hη, hCompare⟩ := gaussian_fixed_precision_open_cell_stability hA hζ hD hρ
  refine ⟨η, hη, ?_⟩
  intro N a T ha hT hN
  have hPath : ∀ᵐ sample ∂gaussianCoefficientMeasure,
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ (gaussianComplexSechSeries sample) z) ∧
        (∀ u : ℝ, gaussianComplexSechSeries sample (u : ℂ) = (gaussianRegularProcess u sample : ℂ)) := by
    filter_upwards [gaussianComplexSechSeries_analytic_ae, gaussianComplexSechSeries_real_agreement_ae] with sample h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨E₀, hE₀, hNull, hPathGood⟩ := measurable_exception_of_ae hPath
  have hNullReal : gaussianCoefficientMeasure.real E₀ = 0 := by
    change (gaussianCoefficientMeasure E₀).toReal = 0
    rw [hNull, ENNReal.toReal_zero]
  obtain ⟨E₁, hE₁, hP₁, hGood⟩ := hCompare N a T (by linarith only [ha]) hT hN
  refine ⟨E₀ ∪ E₁, hE₀.union hE₁, ?_, ?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add hNullReal.le hP₁).trans_eq (zero_add _))
  · intro sample hOutside X hX hXFinite F hApprox
    have hNo₀ : sample ∉ E₀ := fun h => hOutside (Or.inl h)
    have hNo₁ : sample ∉ E₁ := fun h => hOutside (Or.inr h)
    have hPathSample := hPathGood sample hNo₀
    obtain ⟨Z, hZ, hStable⟩ := hGood sample hNo₁
    let B := Z ∪ F
    have hCard : (B.card : ℝ) ≤ ζ * T + F.card := by
      have hh : (B.card : ℝ) ≤ (Z.card : ℝ) + F.card := by exact_mod_cast card_union_le Z F
      linarith only [hh, hZ]
    refine ⟨B, hCard, ?_⟩
    have hGFinite := gaussianRegularProcess_compact_zeros_finite sample (Icc a (a + (N : ℝ))) isCompact_Icc
    apply unit_cell_two_sided_root_assembly (fun u => (X (u : ℂ)).re)
      (fun u => gaussianRegularProcess u sample) a N B hXFinite hGFinite
    intro i hi
    have hNotZ : i ∉ Z := fun h => hi (mem_union_left F h)
    have hNotF : i ∉ F := fun h => hi (mem_union_right Z h)
    let H (z : ℂ) := X z - gaussianComplexSechSeries sample z
    have hH : AnalyticOnNhd ℂ H (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) := by
      intro z hz
      have hBounds := closed_real_tube_coordinate_bounds hz
      have hx : 0 ≤ z.re := by linarith only [hBounds.1, ha, hρsmall, Nat.cast_nonneg (α := ℝ) i.val]
      have hy : |z.im| ≤ 1 / 4 := hBounds.2.2.trans (by linarith only [hρsmall])
      exact (hX z hx hy).sub (hPathSample.1 z hx hy)
    have hLocal := hStable i hNotZ H hH (hApprox i hNotF)
    have hReal (u : ℝ) : gaussianRegularProcess u sample + (H (u : ℂ)).re = (X (u : ℂ)).re := by
      dsimp only [H]
      rw [Complex.sub_re, hPathSample.2 u, Complex.ofReal_re]
      ring
    simpa only [hReal] using hLocal.symm

end KacSecondMomentLimitSet
