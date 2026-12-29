import KacSecondMomentLimitSet.DeletedCellFieldApproximation
import KacSecondMomentLimitSet.GeometricPolynomialCompression

set_option autoImplicit false

open Polynomial Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem geometricBadLabels_sum_eq (A W : ℕ → ℝ) (cut : ℝ) (K : ℕ) :
    (∑ s ∈ geometricBadLabels A cut K, W (geometricBlockLabelIndex s)) =
      ∑ k ∈ range K, if cut ≤ A k then W k else 0 := by
  classical
  simp only [geometricBadLabels, sum_map, geometricBlockLabelEmbedding, Function.Embedding.coeFn_mk,
    geometricBlockLabel_left_inverse, sum_filter]

noncomputable def geometricHalfLatticeConstant : ℝ :=
  2 * Real.exp ((1 / 2 : ℝ) * geometricLogSpacing) * (1 + 2 / ((1 / 2 : ℝ) * geometricLogSpacing))

theorem geometricHalfLatticeConstant_pos : 0 < geometricHalfLatticeConstant := by
  have hh := geometricLogSpacing_positive
  unfold geometricHalfLatticeConstant
  positivity

set_option maxHeartbeats 4000000 in
theorem geometric_signed_deleted_cell_approximation
    {m₀ : ℕ} (hm₀ : 0 < m₀) (N K M : ℕ) (β : ℝ) (a b : ℕ → ℝ) (A : ℕ → ℝ)
    (hEnd : N + 1 ≤ growingBlockStart (geometricBlockLength m₀) K)
    {w ρ u cut : ℝ} (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 1 / 4) (hu : ρ ≤ u) (hCut : 0 ≤ cut)
    (hA : ∀ k, 0 ≤ A k) (hInitial : (1 / 2 : ℝ) * Real.log (m₀ : ℝ) + 1 ≤ u - ρ)
    (hPrefix : ∀ k < K, ∀ r ≤ geometricBlockLength m₀ k,
      |∑ i ∈ range r, signedCoefficientDifference β a b (growingBlockStart (geometricBlockLength m₀) k + i)| ≤
        A k * Real.sqrt (geometricBlockLength m₀ k : ℝ)) :
    ∃ F : Finset (Fin M),
      (F.card : ℝ) ≤ (4 * w + 4 * ρ + 2) * (geometricBadLabels A cut K).card +
        4 * (∑ k ∈ range K, if cut ≤ A k then Real.log (max 1 (A k)) else 0) ∧
      ∀ j ∉ F, ∀ z ∈ closedRealTube (u + (j.val : ℝ)) (u + (j.val : ℝ) + 1) ρ,
        ‖(Complex.cosh z)⁻¹ *
          ((kacPolynomial a N).eval₂ Complex.ofRealHom ((β : ℂ) * Complex.tanh z) -
            (kacPolynomial b N).eval₂ Complex.ofRealHom ((β : ℂ) * Complex.tanh z))‖ ≤
          (18 * Real.exp 2) * (cut * geometricLatticeConstant + Real.exp (-w) * geometricHalfLatticeConstant) := by
  classical
  let d := geometricBlockLength m₀
  let S := geometricBlockLabels K
  let B := geometricBadLabels A cut K
  let l (s : Bool × ℕ) := growingBlockStart d (geometricBlockLabelIndex s)
  let n (s : Bool × ℕ) := d (geometricBlockLabelIndex s) - 1
  let m (s : Bool × ℕ) : ℝ := (d (geometricBlockLabelIndex s) : ℝ)
  let Ac (s : Bool × ℕ) := A (geometricBlockLabelIndex s)
  let W (s : Bool × ℕ) := Real.log (max 1 (Ac s))
  let coeff (s : Bool × ℕ) (i : ℕ) := rowMask (signedCoefficientDifference β a b) N (l s + i)
  have hm (s : Bool × ℕ) (_hs : s ∈ S) : 0 < m s := by
    change (0 : ℝ) < (geometricBlockLength m₀ (geometricBlockLabelIndex s) : ℝ)
    exact_mod_cast geometricBlockLength_pos hm₀ _
  have hAc (s : Bool × ℕ) (_hs : s ∈ S) : 0 ≤ Ac s := hA _
  have hW (s : Bool × ℕ) (_hs : s ∈ B) : 0 ≤ W s := Real.log_nonneg (le_max_left _ _)
  have hAmplitude (s : Bool × ℕ) (_hs : s ∈ B) : Ac s ≤ Real.exp (W s) := by
    rw [show W s = Real.log (max 1 (Ac s)) from rfl, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _
  have hSmall (s : Bool × ℕ) (hs : s ∈ S) (hNot : s ∉ B) : Ac s ≤ cut :=
    geometricBadLabels_good_amplitude A cut K (mem_sdiff.mpr ⟨hs, hNot⟩)
  have hSupport (s : Bool × ℕ) (_hs : s ∈ S) :
      m s ≤ (l s : ℝ) ∨ (1 / 2) * Real.log (m s) + 1 ≤ u - ρ :=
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
  obtain ⟨F, hF, hApprox⟩ := deterministic_deleted_cell_field_approximation S B
    (geometricBadLabels_subset A cut K) coeff l n m Ac W geometricLogSpacing_positive
    hw hρ hρSmall hu hCut M hm hAc hW hAmplitude hSmall hMaskedPrefix hSupport hCenters
  refine ⟨F, ?_, ?_⟩
  · have hSum := geometricBadLabels_sum_eq A (fun k => Real.log (max 1 (A k))) cut K
    dsimp only [B, W, Ac] at hF
    rw [hSum] at hF
    exact hF
  · intro j hj z hz
    have hh := hApprox j hj z hz
    dsimp only [S, coeff, l, n, d] at hh
    rw [signed_polynomial_difference_eq_geometric_block_field hm₀ N K β a b hEnd z] at hh
    exact hh

end KacSecondMomentLimitSet
