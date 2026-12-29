import KacSecondMomentLimitSet.FixedAnalyticCellStability
import KacSecondMomentLimitSet.GaussianUnitLargeValues

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem gaussian_fixed_precision_robust_cells {A ζ D ρ : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ η V : ℝ, 0 < η ∧ 0 < V ∧ ∀ (N : ℕ) (a T : ℝ), 0 < a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 384 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E, ∃ B : Finset (Fin N), (B.card : ℝ) ≤ ζ * T ∧ ∀ i ∉ B,
          (∀ u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1), |gaussianRegularProcess u sample| ≤ V) ∧
          ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) →
          (∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ, ‖H z‖ ≤ η) →
          {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ gaussianRegularProcess u sample = 0}.ncard =
            {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧
              gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard := by
  classical
  obtain ⟨δ, M, hδ, _hδone, hM, m, hMesh, hTransverse⟩ := gaussian_fixed_precision_cell_transversality hA (half_pos hζ) hD
  let Λ := 128 * (D + A * Real.log 2) / ζ
  have hΛ : 0 < Λ := by
    dsimp only [Λ]
    exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hD
      (mul_nonneg hA (Real.log_nonneg (by norm_num))))) hζ
  have hRate : 64 * (D + A * Real.log 2) ≤ Λ * (ζ / 2) := by
    dsimp only [Λ]
    have hEq : (128 * (D + A * Real.log 2) / ζ) * (ζ / 2) = 64 * (D + A * Real.log 2) := by
      field_simp [hζ.ne'] <;> ring
    exact hEq.ge
  obtain ⟨W, hW, hValueTail⟩ := gaussian_unit_large_value_count_tail hΛ hRate
  let V := W + M
  have hV : 0 < V := by dsimp only [V]; linarith only [hW, hM]
  let η := δ / (4 * (1 + 2 / ρ))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηId : (1 + 2 / ρ) * η = δ / 4 := by
    dsimp only [η]
    field_simp [(show 0 < 1 + 2 / ρ by positivity).ne']
  have hFactor : 0 ≤ 2 / ρ := by positivity
  have hηsmall : η < δ := by
    have hh := mul_nonneg hFactor hη.le
    nlinarith only [hηId, hδ, hh]
  have hηder : (2 / ρ) * η < δ := by nlinarith only [hηId, hδ, hη]
  refine ⟨η, V, hη, hV, ?_⟩
  intro N a T ha hT hN
  obtain ⟨E₀, hE₀, hP₀, hGood₀⟩ := hTransverse N a T ha hT hN
  let large (i : Fin N) : Set (ℕ → ℝ) := {sample | W ≤ |gaussianRegularProcess (a + (i.val : ℝ)) sample|}
  let E₁ : Set (ℕ → ℝ) := {sample | (ζ / 2) * T ≤ (finiteCandidateCellCount large sample : ℝ)}
  have hE₁ : MeasurableSet E₁ := measurableSet_candidate_count_excess large
    (fun i => measurableSet_le measurable_const (measurable_gaussianRegularProcess _).abs) _
  have hP₁ : gaussianCoefficientMeasure.real E₁ ≤ 128 * Real.exp (-(D * T)) := by
    convert hValueTail N a T ha hT hN using 1
  refine ⟨E₀ ∪ E₁, hE₀.union hE₁, (measureReal_union_le _ _).trans
    ((add_le_add hP₀ hP₁).trans_eq (by ring)), ?_⟩
  intro sample hSample
  have hNo₀ : sample ∉ E₀ := fun h => hSample (Or.inl h)
  have hNo₁ : sample ∉ E₁ := fun h => hSample (Or.inr h)
  let B₀ := (univ : Finset (Fin N)).filter (fun i => sample ∈ fixedGaussianCellBad (a + (i.val : ℝ)) m δ M)
  let B₁ := (univ : Finset (Fin N)).filter (fun i => sample ∈ large i)
  have hB₀ : (B₀.card : ℝ) ≤ (ζ / 2) * T := hGood₀ sample hNo₀
  have hB₁ : (B₁.card : ℝ) ≤ (ζ / 2) * T := (lt_of_not_ge hNo₁).le
  refine ⟨B₀ ∪ B₁, ?_, ?_⟩
  · have hCard : ((B₀ ∪ B₁).card : ℝ) ≤ (B₀.card : ℝ) + B₁.card := by exact_mod_cast Finset.card_union_le B₀ B₁
    linarith only [hCard, hB₀, hB₁]
  · intro i hi
    have hNoBad : sample ∉ fixedGaussianCellBad (a + (i.val : ℝ)) m δ M := by
      intro h
      exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hSmallValue : |gaussianRegularProcess (a + (i.val : ℝ)) sample| < W := by
      apply lt_of_not_ge
      intro h
      exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    refine ⟨?_, fun H hH hBound => fixed_analytic_cell_root_stability hδ (zero_le_one.trans hM)
      hMesh hρ hηsmall hηder hNoBad H hH hBound⟩
    intro u hu
    have hDeriv (t : ℝ) (ht : t ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1)) :
        ‖deriv (fun v => gaussianRegularProcess v sample) t‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact le_of_not_gt (fun h => hNoBad (Or.inr ⟨t, ht, Or.inl h⟩))
    have hLeft : a + (i.val : ℝ) ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) := ⟨le_rfl, by linarith⟩
    have hVariation := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (gaussianRegularProcess_analytic sample t (mem_univ t)).differentiableAt)
      hDeriv (convex_Icc _ _) hLeft hu
    have hDistance : ‖u - (a + (i.val : ℝ))‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith only [hu.2]
    have hProduct := mul_le_mul_of_nonneg_left hDistance (zero_le_one.trans hM)
    have hTri := abs_add_le (gaussianRegularProcess u sample - gaussianRegularProcess (a + (i.val : ℝ)) sample)
      (gaussianRegularProcess (a + (i.val : ℝ)) sample)
    simp only [sub_add_cancel] at hTri
    rw [Real.norm_eq_abs] at hVariation
    dsimp only [V]
    nlinarith only [hVariation, hProduct, hSmallValue, hTri]

end KacSecondMomentLimitSet
