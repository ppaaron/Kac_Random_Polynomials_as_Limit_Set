import KacSecondMomentLimitSet.GaussianRobustCells
import KacSecondMomentLimitSet.FixedDegreeProfileGoodCells

set_option autoImplicit false

open Polynomial MeasureTheory Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem gaussian_fixed_degree_polynomial_cell_comparison (q : ℕ) {A ζ D ρ : ℝ}
    (hA : 0 ≤ A) (hζ : 0 < ζ) (hD : 0 < D) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 1000) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ (N : ℕ) (a T : ℝ), 2 ≤ a → 0 ≤ T → (N : ℝ) ≤ A * T →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussianCoefficientMeasure.real E ≤ 384 * Real.exp (-(D * T)) ∧
        ∀ sample ∉ E, ∃ B : Finset (Fin N), (B.card : ℝ) ≤ ζ * T ∧
          ∀ P : ℝ[X], P.natDegree ≤ q → ∃ F : Finset (Fin N), (F.card : ℝ) ≤ C ∧
            ∀ i ∉ B ∪ F, ∀ H : ℂ → ℂ,
              AnalyticOnNhd ℂ H (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) →
              (∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ, ‖H z‖ ≤ η) →
              {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧
                gaussianRegularProcess u sample + polynomialSechProfile P u + (H (u : ℂ)).re = 0}.ncard ≤
                {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ gaussianRegularProcess u sample = 0}.ncard := by
  classical
  obtain ⟨ε, V, hε, hV, hGaussian⟩ := gaussian_fixed_precision_robust_cells hA hζ hD hρ
  obtain ⟨C, hC, hCover⟩ := fixed_degree_profile_good_cell_cover q hρsmall (half_pos hε) (show 0 ≤ V + ε by positivity)
  refine ⟨ε / 2, C, half_pos hε, hC, ?_⟩
  intro N a T ha hT hN
  obtain ⟨E, hE, hProb, hEvent⟩ := hGaussian N a T (by linarith only [ha]) hT hN
  refine ⟨E, hE, hProb, ?_⟩
  intro sample hSample
  obtain ⟨B, hB, hGood⟩ := hEvent sample hSample
  refine ⟨B, hB, ?_⟩
  intro P hP
  obtain ⟨F, hF, hAlternative⟩ := hCover N P hP a ha
  refine ⟨F, hF, ?_⟩
  intro i hi H hH hBound
  have hiB : i ∉ B := fun h => hi (mem_union_left F h)
  have hiF : i ∉ F := fun h => hi (mem_union_right B h)
  have hGaussianCell := hGood i hiB
  rcases hAlternative i hiF with hSmall | hLarge
  · have hTotalAnalytic := hSmall.1.add hH
    have hTotalBound (z : ℂ) (hz : z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) :
        ‖(complexPolynomialSechProfile P + H) z‖ ≤ ε := by
      change ‖complexPolynomialSechProfile P z + H z‖ ≤ ε
      exact (norm_add_le _ _).trans ((add_le_add (hSmall.2 z hz) (hBound z hz)).trans_eq (by ring))
    have hCount := hGaussianCell.2 (complexPolynomialSechProfile P + H) hTotalAnalytic hTotalBound
    have hReal (u : ℝ) : ((complexPolynomialSechProfile P + H) (u : ℂ)).re =
        polynomialSechProfile P u + (H (u : ℂ)).re := by
      rw [Pi.add_apply, Complex.add_re, complexPolynomialSechProfile_ofReal, Complex.ofReal_re]
    simp only [hReal, ← add_assoc] at hCount
    exact hCount.symm.le
  · have hNoZero (u : ℝ) (hu : u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1)) :
        gaussianRegularProcess u sample + polynomialSechProfile P u + (H (u : ℂ)).re ≠ 0 := by
      intro hZero
      have hAbsG := hGaussianCell.1 u hu
      have hPoint : (u : ℂ) ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ :=
        ⟨u, hu, by simpa only [sub_self, norm_zero] using hρ.le⟩
      have hAbsH : |(H (u : ℂ)).re| ≤ ε / 2 := (Complex.abs_re_le_norm _).trans (hBound _ hPoint)
      have hAbsP := hLarge u hu
      have hIdentity : polynomialSechProfile P u = -gaussianRegularProcess u sample + -(H (u : ℂ)).re := by
        linarith only [hZero]
      have hTri := abs_add_le (-gaussianRegularProcess u sample) (-(H (u : ℂ)).re)
      rw [← hIdentity, abs_neg, abs_neg] at hTri
      linarith only [hAbsG, hAbsH, hAbsP, hTri, hε]
    have hEmpty : {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧
        gaussianRegularProcess u sample + polynomialSechProfile P u + (H (u : ℂ)).re = 0} = ∅ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu, hZero⟩
      exact hNoZero u hu hZero
    rw [hEmpty, Set.ncard_empty]
    exact Nat.zero_le _

end KacSecondMomentLimitSet
