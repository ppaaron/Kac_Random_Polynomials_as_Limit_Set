import KacSecondMomentLimitSet.GaussianFixedPrecisionTransversality
import KacFiniteMomentLimitSet.AnalyticTubeRealC1

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem fixed_analytic_cell_root_stability {a δ M ρ η : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMesh : M / ((m : ℝ) + 1) ≤ δ)
    (hρ : 0 < ρ) (hη : η < δ) (hηder : (2 / ρ) * η < δ)
    {sample : ℕ → ℝ} (hGood : sample ∉ fixedGaussianCellBad a m δ M)
    (H : ℂ → ℂ) (hH : AnalyticOnNhd ℂ H (closedRealTube a (a + 1) ρ))
    (hBound : ∀ z ∈ closedRealTube a (a + 1) ρ, ‖H z‖ ≤ η) :
    {u | u ∈ Icc a (a + 1) ∧ gaussianRegularProcess u sample = 0}.ncard =
      {u | u ∈ Icc a (a + 1) ∧ gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard := by
  have hC1 := analytic_tube_real_C1_bound hρ hH hBound
  apply fixedGaussianCellBad_good_root_stability hδ hM hMesh hGood
    (fun u => gaussianRegularProcess u sample + (H (u : ℂ)).re)
    ((gaussianRegularProcess_continuous sample).continuousOn.add hC1.1)
  · intro u hu
    have hh := (hC1.2 u hu).1
    simpa only [sub_add_cancel_left, abs_neg] using hh.trans_lt hη
  · intro u hu
    have hHDiff : DifferentiableAt ℝ (fun t : ℝ => (H (t : ℂ)).re) u :=
      (((hH (u : ℂ) ⟨u, hu, by simpa only [sub_self, norm_zero] using hρ.le⟩).differentiableAt.hasDerivAt).real_of_complex).differentiableAt
    have hAdd := deriv_add (gaussianRegularProcess_analytic sample u (mem_univ u)).differentiableAt hHDiff
    change deriv (fun t : ℝ => gaussianRegularProcess t sample + (H (t : ℂ)).re) u =
      deriv (fun t => gaussianRegularProcess t sample) u + deriv (fun t : ℝ => (H (t : ℂ)).re) u at hAdd
    rw [hAdd, sub_add_cancel_left, abs_neg]
    exact ((hC1.2 u hu).2).trans_lt hηder

theorem gaussian_fixed_precision_analytic_cell_stability {A ζ D ρ : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (a T : ℝ), 0 < a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 256 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E, ∃ B : Finset (Fin N), (B.card : ℝ) ≤ ζ * T ∧ ∀ i ∉ B,
          ∀ H : ℂ → ℂ,
          AnalyticOnNhd ℂ H (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) →
          (∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ, ‖H z‖ ≤ η) →
          {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ gaussianRegularProcess u sample = 0}.ncard =
            {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧
              gaussianRegularProcess u sample + (H (u : ℂ)).re = 0}.ncard := by
  classical
  obtain ⟨δ, M, hδ, _hδone, hM, m, hMesh, hEvent⟩ := gaussian_fixed_precision_cell_transversality hA hζ hD
  let η := δ / (4 * (1 + 2 / ρ))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hId : (1 + 2 / ρ) * η = δ / 4 := by
    dsimp only [η]
    field_simp [(show 0 < 1 + 2 / ρ by positivity).ne']
  have hρfactor : 0 ≤ 2 / ρ := by positivity
  have hηsmall : η < δ := by
    have hh := mul_nonneg hρfactor hη.le
    nlinarith only [hId, hδ, hh]
  have hηder : (2 / ρ) * η < δ := by nlinarith only [hId, hδ, hη]
  refine ⟨η, hη, ?_⟩
  intro N a T ha hT hN
  obtain ⟨E, hE, hProb, hGood⟩ := hEvent N a T ha hT hN
  refine ⟨E, hE, hProb, ?_⟩
  intro sample hSample
  let B := (univ : Finset (Fin N)).filter (fun i => sample ∈ fixedGaussianCellBad (a + (i.val : ℝ)) m δ M)
  have hB : (B.card : ℝ) ≤ ζ * T := by
    have hh := hGood sample hSample
    exact hh
  refine ⟨B, hB, ?_⟩
  intro i hi H hH hBound
  have hNo : sample ∉ fixedGaussianCellBad (a + (i.val : ℝ)) m δ M := by
    intro h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  exact fixed_analytic_cell_root_stability hδ (zero_le_one.trans hM) hMesh hρ hηsmall hηder hNo H hH hBound

end KacSecondMomentLimitSet
