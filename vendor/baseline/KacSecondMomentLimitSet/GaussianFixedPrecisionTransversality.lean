import KacSecondMomentLimitSet.FixedGaussianCellTests
import KacSecondMomentLimitSet.FixedGaussianTestParameters
import KacSecondMomentLimitSet.GaussianUnitTestCountBounds
import KacSecondMomentLimitSet.FiniteTestCountUnions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem gaussian_fixed_precision_cell_transversality {A ζ D : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < 1 ∧ 1 ≤ M ∧ ∃ m : ℕ,
      M / ((m : ℝ) + 1) ≤ δ ∧ ∀ (N : ℕ) (a T : ℝ), 0 < a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 256 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E,
          (finiteCandidateCellCount (fun i : Fin N => fixedGaussianCellBad (a + (i.val : ℝ)) m δ M) sample : ℝ) ≤ ζ * T := by
  classical
  let Λ := 192 * (D + A * Real.log 2) / ζ
  have hΛ : 0 < Λ := by
    dsimp only [Λ]
    exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hD
      (mul_nonneg hA (Real.log_nonneg (by norm_num))))) hζ
  have hRate : 64 * (D + A * Real.log 2) ≤ Λ * (ζ / 3) := by
    dsimp only [Λ]
    have hEq : (192 * (D + A * Real.log 2) / ζ) * (ζ / 3) = 64 * (D + A * Real.log 2) := by
      field_simp [hζ.ne'] <;> ring
    exact hEq.ge
  obtain ⟨M₀, hM₀, hDerivative⟩ := gaussian_unit_derivative_count_tail hΛ hRate
  let M := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨δ, hδ, hδone, m, hMesh, hSmallValue, hSmallJet⟩ := exists_fixed_gaussian_cell_test_parameters (Λ := Λ) hM
  refine ⟨δ, M, hδ, hδone, hM, m, hMesh, ?_⟩
  intro N a T ha hT hN
  let Ev (i : Fin N) := gaussianEndpointCellBad (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) δ
  let Ej (i : Fin N) := gaussianGridJetCellBad (a + (i.val : ℝ)) m δ
  let Ed (i : Fin N) := gaussianUnitDerivativeBad (a + (i.val : ℝ)) M
  let Ed₀ (i : Fin N) := gaussianUnitDerivativeBad (a + (i.val : ℝ)) M₀
  let E : Set (ℕ → ℝ) := {sample | ζ * T ≤
    (finiteCandidateCellCount (fun i : Fin N => fixedGaussianCellBad (a + (i.val : ℝ)) m δ M) sample : ℝ)}
  have hEv : gaussianCoefficientMeasure.real {sample | (ζ / 3) * T ≤ (finiteCandidateCellCount Ev sample : ℝ)} ≤
      64 * Real.exp (-(D * T)) :=
    gaussian_unit_endpoint_test_count_tail N a hΛ.le hT hδ.le hN hRate hSmallValue
  have hEj : gaussianCoefficientMeasure.real {sample | (ζ / 3) * T ≤ (finiteCandidateCellCount Ej sample : ℝ)} ≤
      64 * Real.exp (-(D * T)) :=
    gaussian_unit_grid_jet_test_count_tail N m a hΛ.le hT hδ.le hN hRate hSmallJet
  have hEd₀ : gaussianCoefficientMeasure.real {sample | (ζ / 3) * T ≤ (finiteCandidateCellCount Ed₀ sample : ℝ)} ≤
      128 * Real.exp (-(D * T)) := by
    have hh := hDerivative N a T ha hT hN
    convert hh using 1
  have hMonotone (sample : ℕ → ℝ) : finiteCandidateCellCount Ed sample ≤ finiteCandidateCellCount Ed₀ sample := by
    dsimp only [finiteCandidateCellCount]
    apply Finset.card_le_card
    intro i hi
    have hBad : sample ∈ gaussianUnitDerivativeBad (a + (i.val : ℝ)) M := (mem_filter.mp hi).2
    obtain ⟨x, hx, hAlt⟩ := hBad
    refine mem_filter.mpr ⟨(mem_filter.mp hi).1, x, hx, ?_⟩
    exact hAlt.imp (fun h => (le_max_right 1 M₀).trans_lt h) (fun h => (le_max_right 1 M₀).trans_lt h)
  have hEd : gaussianCoefficientMeasure.real {sample | (ζ / 3) * T ≤ (finiteCandidateCellCount Ed sample : ℝ)} ≤
      128 * Real.exp (-(D * T)) := by
    refine (measureReal_mono ?_).trans hEd₀
    intro sample h
    change (ζ / 3) * T ≤ (finiteCandidateCellCount Ed sample : ℝ) at h
    change (ζ / 3) * T ≤ (finiteCandidateCellCount Ed₀ sample : ℝ)
    exact h.trans (Nat.cast_le.mpr (hMonotone sample))
  have hSubset := three_test_count_excess_subset Ev Ej Ed (ζ * T)
  have hArg : (ζ * T) / 3 = (ζ / 3) * T := by ring
  simp only [hArg] at hSubset
  refine ⟨E, measurableSet_candidate_count_excess _ (fun i => measurableSet_fixedGaussianCellBad _ _ _ _) (ζ * T), ?_, ?_⟩
  · have hBound := (measureReal_mono hSubset).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hEv hEj)) hEd))
    exact hBound.trans_eq (by ring)
  · intro sample hGood
    exact (lt_of_not_ge hGood).le

end KacSecondMomentLimitSet
