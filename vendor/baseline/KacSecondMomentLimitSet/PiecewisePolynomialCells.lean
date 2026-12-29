import KacSecondMomentLimitSet.CompactComponentCells
import KacSecondMomentLimitSet.FixedPolynomialCellComparison
import KacSecondMomentLimitSet.CompressionTubeSides

set_option autoImplicit false

open Polynomial Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem piecewise_polynomial_cell_comparison
    (q N : ℕ) (a ρ η C : ℝ) (ha : 2 ≤ a) (hρ : ρ ≤ 1 / 1000)
    (sample : ℕ → ℝ) (X : ℂ → ℂ) (B : Finset (Fin N))
    (hX : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 → AnalyticAt ℂ X z)
    (hAnalytic : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 / 4 →
      AnalyticAt ℂ (gaussianComplexSechSeries sample) z)
    (hReal : ∀ u : ℝ, gaussianComplexSechSeries sample (u : ℂ) = (gaussianRegularProcess u sample : ℂ))
    (hCompare : ∀ P : ℝ[X], P.natDegree ≤ q → ∃ F : Finset (Fin N), (F.card : ℝ) ≤ C ∧
      ∀ i ∉ B ∪ F, ∀ H : ℂ → ℂ,
        AnalyticOnNhd ℂ H (closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ) →
        (∀ z ∈ closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ, ‖H z‖ ≤ η) →
        {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧
          gaussianRegularProcess u sample + polynomialSechProfile P u + (H (u : ℂ)).re = 0}.ncard ≤
          {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ gaussianRegularProcess u sample = 0}.ncard)
    (G : Set ℝ) (hCompact : IsCompact G) (hInside : G ⊆ Icc a (a + (N : ℝ)))
    (hFinite : (connectedComponentsOfSet G).Finite)
    (hPiece : ∀ c e : ℝ, c ≤ e → Icc c e ⊆ G → ∃ P : ℝ[X], P.natDegree ≤ q ∧
      ∀ z ∈ closedRealTube c e ρ,
        ‖X z - gaussianComplexSechSeries sample z - complexPolynomialSechProfile P z‖ ≤ η) :
    ∃ F : Finset (Fin N), (F.card : ℝ) ≤ C * ((connectedComponentsOfSet G).ncard : ℝ) ∧
      ∀ i ∉ B ∪ F, Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ⊆ G →
        {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ (X (u : ℂ)).re = 0}.ncard ≤
          {u | u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ∧ gaussianRegularProcess u sample = 0}.ncard := by
  classical
  obtain ⟨S, hSCard, hS, hCellCover⟩ := compact_component_interval_cell_cover hCompact hFinite
  have hSelect (J : Set ℝ) : ∃ P : ℝ[X], P.natDegree ≤ q ∧ (J ∈ S →
      ∀ z ∈ closedRealTube (sInf J) (sSup J) ρ,
        ‖X z - gaussianComplexSechSeries sample z - complexPolynomialSechProfile P z‖ ≤ η) := by
    by_cases hJ : J ∈ S
    · have hJData := hS J hJ
      have hSub : Icc (sInf J) (sSup J) ⊆ G := by rw [← hJData.2.1]; exact hJData.2.2
      obtain ⟨P, hP, hError⟩ := hPiece (sInf J) (sSup J) hJData.1 hSub
      exact ⟨P, hP, fun _ => hError⟩
    · exact ⟨0, by simp, fun h => False.elim (hJ h)⟩
  choose P hP using hSelect
  choose F hFCard hF using (fun J : Set ℝ => hCompare (P J) (hP J).1)
  let Z := S.biUnion F
  have hZ : (Z.card : ℝ) ≤ C * ((connectedComponentsOfSet G).ncard : ℝ) := by
    calc
      _ ≤ ∑ J ∈ S, ((F J).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _J ∈ S, C := sum_le_sum (fun J _ => hFCard J)
      _ = _ := by simp only [sum_const, nsmul_eq_mul, hSCard]; ring
  refine ⟨Z, hZ, ?_⟩
  intro i hi hCell
  have hOrder : a + (i.val : ℝ) ≤ a + (i.val : ℝ) + 1 := by linarith
  obtain ⟨J, hJ, hCellJ⟩ := hCellCover _ _ hOrder hCell
  have hJData := hS J hJ
  have hMinJ : sInf J ∈ J := (Set.ext_iff.mp hJData.2.1 (sInf J)).mpr ⟨le_rfl, hJData.1⟩
  have hMin : a ≤ sInf J := (hInside (hJData.2.2 hMinJ)).1
  have hGeom (z : ℂ) (hz : z ∈ closedRealTube (sInf J) (sSup J) ρ) :
      0 ≤ z.re ∧ |z.im| ≤ 1 / 4 := by
    have hh := closed_real_tube_coordinate_bounds hz
    exact ⟨by linarith only [hh.1, hMin, ha, hρ], by linarith only [hh.2.2, hρ]⟩
  let H (z : ℂ) := X z - gaussianComplexSechSeries sample z - complexPolynomialSechProfile (P J) z
  have hH : AnalyticOnNhd ℂ H (closedRealTube (sInf J) (sSup J) ρ) := by
    intro z hz
    have hh := hGeom z hz
    exact ((hX z hh.1 hh.2).sub (hAnalytic z hh.1 hh.2)).sub
      (analyticAt_real_polynomial_sech_section (P J) hh.1 hh.2)
  have hTube : closedRealTube (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1) ρ ⊆
      closedRealTube (sInf J) (sSup J) ρ := by
    rintro z ⟨u, hu, hz⟩
    have huJ : u ∈ Icc (sInf J) (sSup J) := by rw [← hJData.2.1]; exact hCellJ hu
    exact ⟨u, huJ, hz⟩
  have hiB : i ∉ B := fun h => hi (mem_union_left Z h)
  have hiF : i ∉ F J := fun h => hi (mem_union_right B (mem_biUnion.mpr ⟨J, hJ, h⟩))
  have hCount := hF J i (fun h => (mem_union.mp h).elim hiB hiF) H (hH.mono hTube)
    (fun z hz => (hP J).2 hJ z (hTube hz))
  have hIdentity (u : ℝ) : gaussianRegularProcess u sample + polynomialSechProfile (P J) u + (H (u : ℂ)).re = (X (u : ℂ)).re := by
    dsimp only [H]
    rw [Complex.sub_re, Complex.sub_re, hReal, complexPolynomialSechProfile_ofReal, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
    ring
  simpa only [hIdentity] using hCount

end KacSecondMomentLimitSet
