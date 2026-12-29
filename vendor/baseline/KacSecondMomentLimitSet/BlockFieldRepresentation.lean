import KacSecondMomentLimitSet.DeterministicCompression
import KacSecondMomentLimitSet.GoodBlockBounds
import KacSecondMomentLimitSet.RealSechSections

set_option autoImplicit false

open Polynomial Metric Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem deterministic_block_field_representation
    (S B : Finset (Bool × ℕ)) (hBS : B ⊆ S)
    (a : (Bool × ℕ) → ℕ → ℝ) (l n : (Bool × ℕ) → ℕ) (m A ω : (Bool × ℕ) → ℝ)
    {τ L w ρ u v ε : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hρsmall : ρ ≤ 1 / 4) (huv : u ≤ v) (hu : ρ ≤ u) (hε : 0 ≤ ε)
    {q : ℕ} (hq : 1 ≤ q)
    (hm : ∀ i ∈ S, 0 < m i) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hω : ∀ i ∈ B, 0 ≤ ω i) (hAω : ∀ i ∈ B, A i ≤ Real.exp (ω i))
    (hSmall : ∀ i ∈ S \ B, A i ≤ ε)
    (hDegree : ∀ i ∈ S, ((l i + n i : ℕ) : ℝ) ≤ 2 * m i)
    (hPrefix : ∀ i ∈ S, ∀ k ≤ n i, |∑ j ∈ range (k + 1), a i j| ≤ A i * Real.sqrt (m i))
    (hSupport : ∀ i ∈ S, m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) + 1 ≤ u - ρ)
    (hCenters : ∀ i ∈ S, (1 / 2) * Real.log (m i) = τ + L * (i.2 : ℝ)) :
    ∃ G : Set ℝ, IsCompact G ∧ G ⊆ Icc u v ∧
      (connectedComponentsOfSet G).Finite ∧ (connectedComponentsOfSet G).ncard ≤ B.card + 1 ∧
      ∃ E : Finset (Fin (realIntervalCellCount u v 1)),
        (E.card : ℝ) ≤ compressionCellCost q w ρ * B.card + (∑ i ∈ B, ω i) / q ∧
        (∀ x ∈ Icc u v, x ∉ G → ∃ i ∈ E,
          x ∈ Icc (realIntervalCellLeft u 1 i.val) (realIntervalCellLeft u 1 i.val + 1)) ∧
        ∀ c d : ℝ, c ≤ d → Icc c d ⊆ G →
          ∃ P : ℝ[X], P.natDegree ≤ q ∧ ∀ z ∈ closedRealTube c d ρ,
          ‖(∑ i ∈ S, (Complex.cosh z)⁻¹ *
              (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)) -
            (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
            (2 * Real.exp L * (1 + 2 / L)) * (Real.exp (-w) + (18 * Real.exp 2) * ε) := by
  classical
  obtain ⟨G, hCompact, hInside, hFin, hComp, E, hECard, hCover, hApprox⟩ :=
    deterministic_geometric_block_compression B a l n m A ω hL hw hρ hρsmall huv hu hq
      (fun i hi => hm i (hBS hi)) (fun i hi => hA i (hBS hi)) hω hAω
      (fun i hi => hDegree i (hBS hi)) (fun i hi => hPrefix i (hBS hi))
      (fun i hi => hSupport i (hBS hi)) (fun i hi => hCenters i (hBS hi))
  refine ⟨G, hCompact, hInside, hFin, hComp, E, hECard, hCover, ?_⟩
  intro c d hcd hGood
  obtain ⟨P, hPdegree, hP⟩ := hApprox c d hcd hGood
  refine ⟨P, hPdegree, ?_⟩
  intro z hz
  have hc : u ≤ c := (hInside (hGood ⟨le_rfl, hcd⟩)).1
  have hTube := closed_real_tube_coordinate_bounds hz
  have hx : 0 ≤ z.re := by linarith only [hTube.1, hc, hu]
  have hy : |z.im| ≤ 1 / 4 := hTube.2.2.trans hρsmall
  have hSub : S \ B ⊆ S := Finset.sdiff_subset
  have hSupportGood (i : Bool × ℕ) (hi : i ∈ S \ B) :
      m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) ≤ z.re := by
    rcases hSupport i (hSub hi) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith only [h, hTube.1, hc])
  have hLattice : (∑ i ∈ S \ B, Real.exp (-|z.re - (1 / 2) * Real.log (m i)|)) ≤
      2 * Real.exp L * (1 + 2 / L) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => (Real.exp_pos _).le)).trans
      (logarithmic_centers_lattice_budget S m hL hCenters z.re)
  have hGoodNorm := finite_good_block_uniform_bound (S \ B) a l n m A hε
    (fun i hi => hm i (hSub hi)) (fun i hi => hA i (hSub hi)) hSmall
    (fun i hi => hPrefix i (hSub hi)) hx hy hSupportGood hLattice
  have hDecomp : (∑ i ∈ S, (Complex.cosh z)⁻¹ *
        (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)) -
        (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z) =
      (∑ i ∈ S \ B, (Complex.cosh z)⁻¹ *
        (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)) +
      ((∑ i ∈ B, (Complex.cosh z)⁻¹ *
        (realShiftedBlockPolynomial (a i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)) -
        (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)) := by
    rw [← Finset.sum_sdiff hBS]
    ring
  rw [hDecomp]
  exact (norm_add_le _ _).trans ((add_le_add hGoodNorm (hP z hz)).trans_eq (by ring))

end KacSecondMomentLimitSet
