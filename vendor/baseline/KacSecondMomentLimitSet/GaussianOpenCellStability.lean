import KacSecondMomentLimitSet.FixedAnalyticCellStability

set_option autoImplicit false

open MeasureTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem zero_set_Icc_eq_Ioc_of_left_ne (f : ℝ → ℝ) (a b : ℝ) (ha : f a ≠ 0) :
    {u | u ∈ Icc a b ∧ f u = 0} = {u | u ∈ Ioc a b ∧ f u = 0} := by
  ext u
  constructor
  · rintro ⟨hu, hZero⟩
    exact ⟨⟨lt_of_le_of_ne hu.1 (fun hEq => ha (hEq.symm ▸ hZero)), hu.2⟩, hZero⟩
  · exact fun hu => ⟨Ioc_subset_Icc_self hu.1, hu.2⟩

set_option maxHeartbeats 3000000 in
theorem gaussian_fixed_precision_open_cell_stability {A ζ D ρ : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (a T : ℝ), 0 < a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 256 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E, ∃ B : Finset (Fin N), (B.card : ℝ) ≤ ζ * T ∧ ∀ i ∉ B,
          ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) →
          (∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ, ‖H z‖ ≤ η) →
          {u | u ∈ Ioc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ gaussianRegularProcess u sample = 0}.ncard =
            {u | u ∈ Ioc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧
              gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard := by
  classical
  obtain ⟨δ, M, hδ, _hδone, hM, m, hMesh, hEvent⟩ := gaussian_fixed_precision_cell_transversality hA hζ hD
  let η := δ / (4 * (1 + 2 / ρ))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hIdentity : (1 + 2 / ρ) * η = δ / 4 := by
    dsimp only [η]
    field_simp [(show 0 < 1 + 2 / ρ by positivity).ne']
  have hρfactor : 0 ≤ 2 / ρ := by positivity
  have hηsmall : η < δ := by
    have hh := mul_nonneg hρfactor hη.le
    nlinarith only [hIdentity, hδ, hh]
  have hηder : (2 / ρ) * η < δ := by nlinarith only [hIdentity, hδ, hη]
  refine ⟨η, hη, ?_⟩
  intro N a T ha hT hN
  obtain ⟨E, hE, hProb, hGood⟩ := hEvent N a T ha hT hN
  refine ⟨E, hE, hProb, ?_⟩
  intro sample hSample
  let B := (univ : Finset (Fin N)).filter (fun i => sample ∈ fixedGaussianCellBad (a + (i.val : ℝ)) m δ M)
  have hB : (B.card : ℝ) ≤ ζ * T := hGood sample hSample
  refine ⟨B, hB, ?_⟩
  intro i hi H hH hBound
  have hNo : sample ∉ fixedGaussianCellBad (a + (i.val : ℝ)) m δ M := by
    intro h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hClosed := fixed_analytic_cell_root_stability hδ (zero_le_one.trans hM) hMesh hρ hηsmall hηder hNo H hH hBound
  have hMargin := (fixedGaussianCellBad_good_transversality hδ (zero_le_one.trans hM) hMesh hNo).1
  have hOriginal : gaussianRegularProcess (a + (i.val : ℝ)) sample ≠ 0 := by
    intro hZero
    rw [hZero, abs_zero] at hMargin
    linarith only [hMargin, hδ]
  have hPerturbed : gaussianRegularProcess (a + (i.val : ℝ)) sample + (H ((a + (i.val : ℝ) : ℝ) : ℂ)).re ≠ 0 := by
    intro hZero
    have hTube : (((a + (i.val : ℝ) : ℝ) : ℂ)) ∈
        closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ :=
      ⟨a + (i.val : ℝ), ⟨le_rfl, by linarith⟩, by simpa only [sub_self, norm_zero] using hρ.le⟩
    have hSmall := (Complex.abs_re_le_norm (H ((a + (i.val : ℝ) : ℝ) : ℂ))).trans (hBound _ hTube)
    have hAbs : |gaussianRegularProcess (a + (i.val : ℝ)) sample| = |(H ((a + (i.val : ℝ) : ℝ) : ℂ)).re| := by
      rw [show gaussianRegularProcess (a + (i.val : ℝ)) sample = -(H ((a + (i.val : ℝ) : ℝ) : ℂ)).re by linarith only [hZero], abs_neg]
    linarith only [hAbs, hMargin, hSmall, hηsmall]
  rw [zero_set_Icc_eq_Ioc_of_left_ne (fun u => gaussianRegularProcess u sample)
      (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) hOriginal,
    zero_set_Icc_eq_Ioc_of_left_ne (fun u => gaussianRegularProcess u sample + (H (u : ℂ)).re)
      (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) hPerturbed] at hClosed
  exact hClosed

end KacSecondMomentLimitSet
