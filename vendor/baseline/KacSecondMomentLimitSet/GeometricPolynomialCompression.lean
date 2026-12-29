import KacSecondMomentLimitSet.BlockFieldRepresentation
import KacSecondMomentLimitSet.FiniteSignedBlockField
import KacSecondMomentLimitSet.GeometricBadLabels
import KacSecondMomentLimitSet.GeometricCompressionParameters

set_option autoImplicit false

open Polynomial MeasureTheory Metric Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem geometric_signed_polynomial_compression
    {m₀ : ℕ} (hm₀ : 0 < m₀) (N K : ℕ) (β : ℝ) (a b : ℕ → ℝ) (A : ℕ → ℝ)
    (hEnd : N + 1 ≤ growingBlockStart (geometricBlockLength m₀) K)
    {w ρ u v ε : ℝ} (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / 4)
    (huv : u ≤ v) (hu : ρ ≤ u) (hε : 0 ≤ ε) {q : ℕ} (hq : 1 ≤ q)
    (hA : ∀ k, 0 ≤ A k)
    (hInitial : (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ u - ρ)
    (hPrefix : ∀ k < K, ∀ r ≤ geometricBlockLength m₀ k,
      |∑ i ∈ range r, signedCoefficientDifference β a b (growingBlockStart (geometricBlockLength m₀) k + i)| ≤
        A k * Real.sqrt (geometricBlockLength m₀ k : ℝ)) :
    ∃ G : Set ℝ, IsCompact G ∧ G ⊆ Icc u v ∧ (connectedComponentsOfSet G).Finite ∧
      (connectedComponentsOfSet G).ncard ≤ (geometricBadLabels A ε K).card + 1 ∧
      ∃ E : Finset (Fin (realIntervalCellCount u v 1)),
        (E.card : ℝ) ≤ compressionCellCost q w ρ * (geometricBadLabels A ε K).card +
          (∑ k ∈ range K, Real.log (max 1 (A k))) / q ∧
        (∀ x ∈ Icc u v, x ∉ G → ∃ i ∈ E,
          x ∈ Icc (realIntervalCellLeft u 1 i.val) (realIntervalCellLeft u 1 i.val + 1)) ∧
        ∀ c d : ℝ, c ≤ d → Icc c d ⊆ G → ∃ P : ℝ[X], P.natDegree ≤ q ∧
          ∀ z ∈ closedRealTube c d ρ,
            ‖(Complex.cosh z)⁻¹ * ((kacPolynomial a N).eval₂ Complex.ofRealHom ((β : ℂ) * Complex.tanh z) -
              (kacPolynomial b N).eval₂ Complex.ofRealHom ((β : ℂ) * Complex.tanh z)) -
              (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
                geometricLatticeConstant * (Real.exp (-w) + (18 * Real.exp 2) * ε) := by
  classical
  let d := geometricBlockLength m₀
  let S := geometricBlockLabels K
  let B := geometricBadLabels A ε K
  let l (s : Bool × ℕ) := growingBlockStart d (geometricBlockLabelIndex s)
  let n (s : Bool × ℕ) := d (geometricBlockLabelIndex s) - 1
  let m (s : Bool × ℕ) : ℝ := (d (geometricBlockLabelIndex s) : ℝ)
  let Ac (s : Bool × ℕ) := A (geometricBlockLabelIndex s)
  let W (s : Bool × ℕ) := Real.log (max 1 (Ac s))
  let coeff (s : Bool × ℕ) (i : ℕ) := rowMask (signedCoefficientDifference β a b) N (l s + i)
  have hSubset : B ⊆ S := geometricBadLabels_subset A ε K
  have hm (s : Bool × ℕ) (_hs : s ∈ S) : 0 < m s := by
    change (0 : ℝ) < (geometricBlockLength m₀ (geometricBlockLabelIndex s) : ℝ)
    exact_mod_cast geometricBlockLength_pos hm₀ (geometricBlockLabelIndex s)
  have hAc (s : Bool × ℕ) (_hs : s ∈ S) : 0 ≤ Ac s := hA _
  have hW (s : Bool × ℕ) (_hs : s ∈ B) : 0 ≤ W s := Real.log_nonneg (le_max_left _ _)
  have hAmplitude (s : Bool × ℕ) (_hs : s ∈ B) : Ac s ≤ Real.exp (W s) := by
    rw [show W s = Real.log (max 1 (Ac s)) from rfl, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _
  have hSmall (s : Bool × ℕ) (hs : s ∈ S \ B) : Ac s ≤ ε := geometricBadLabels_good_amplitude A ε K hs
  have hDegree (s : Bool × ℕ) (_hs : s ∈ S) : ((l s + n s : ℕ) : ℝ) ≤ 2 * m s :=
    geometricBlock_degree_bound m₀ (geometricBlockLabelIndex s)
  have hSupport (s : Bool × ℕ) (_hs : s ∈ S) : m s ≤ (l s : ℝ) ∨ (1 / 2) * Real.log (m s) + 1 ≤ u - ρ :=
    geometricBlock_support (geometricBlockLabelIndex s) hInitial
  have hCenters (s : Bool × ℕ) (hs : s ∈ S) :
      (1 / 2) * Real.log (m s) = (1 / 2) * Real.log (m₀ : ℝ) + geometricLogSpacing * (s.2 : ℝ) := by
    obtain ⟨k, _hk, rfl⟩ := (mem_geometricBlockLabels_iff K s).mp hs
    simpa only [m, d, geometricBlockLabel_left_inverse, geometricLogSpacing] using geometricBlock_log_center hm₀ k
  have hMaskedPrefix (s : Bool × ℕ) (hs : s ∈ S) (j : ℕ) (hj : j ≤ n s) :
      |∑ i ∈ range (j + 1), coeff s i| ≤ Ac s * Real.sqrt (m s) := by
    obtain ⟨k, hk, rfl⟩ := (mem_geometricBlockLabels_iff K s).mp hs
    simp only [coeff, l, n, Ac, m, geometricBlockLabel_left_inverse] at hj ⊢
    have hPos := geometricBlockLength_pos hm₀ k
    exact masked_block_prefix_bound (signedCoefficientDifference β a b) N (growingBlockStart d k) (d k)
      (fun r hr => hPrefix k hk r hr) (j + 1) (by dsimp only [d] at *; omega)
  obtain ⟨G, hCompact, hGInside, hGFinite, hGCard, E, hECard, hCover, hApprox⟩ :=
    deterministic_block_field_representation S B hSubset coeff l n m Ac W geometricLogSpacing_positive
      hw hρ hρsmall huv hu hε hq hm hAc hW hAmplitude hSmall hDegree hMaskedPrefix hSupport hCenters
  have hSumW : (∑ s ∈ B, W s) ≤ ∑ k ∈ range K, Real.log (max 1 (A k)) :=
    geometricBadLabels_sum_le A (fun k => Real.log (max 1 (A k))) ε K (fun k => Real.log_nonneg (le_max_left _ _))
  have hDiv := div_le_div_of_nonneg_right hSumW (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  refine ⟨G, hCompact, hGInside, hGFinite, hGCard, E,
    hECard.trans (add_le_add (le_refl _) hDiv), hCover, ?_⟩
  intro c e hce hInside
  obtain ⟨P, hPdegree, hP⟩ := hApprox c e hce hInside
  refine ⟨P, hPdegree, ?_⟩
  intro z hz
  have hError := hP z hz
  dsimp only [S, coeff, l, n, d] at hError
  rw [signed_polynomial_difference_eq_geometric_block_field hm₀ N K β a b hEnd z] at hError
  exact hError

end KacSecondMomentLimitSet
