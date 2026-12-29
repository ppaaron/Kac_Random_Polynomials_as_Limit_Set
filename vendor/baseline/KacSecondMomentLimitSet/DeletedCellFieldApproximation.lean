import KacSecondMomentLimitSet.SmallDeletedBandBudget
import KacSecondMomentLimitSet.BadBlockKernelBudget

set_option autoImplicit false

open Polynomial Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem deterministic_deleted_cell_field_approximation
    (S B : Finset (Bool × ℕ)) (hBS : B ⊆ S) (coeff : (Bool × ℕ) → ℕ → ℝ)
    (l n : (Bool × ℕ) → ℕ) (m A W : (Bool × ℕ) → ℝ)
    {τ L w ρ a cut : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (hρ : 0 ≤ ρ)
    (hρSmall : ρ ≤ 1 / 4) (ha : ρ ≤ a) (hCut : 0 ≤ cut) (N : ℕ)
    (hm : ∀ i ∈ S, 0 < m i) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hW : ∀ i ∈ B, 0 ≤ W i) (hAmplitude : ∀ i ∈ B, A i ≤ Real.exp (W i))
    (hSmall : ∀ i ∈ S, i ∉ B → A i ≤ cut)
    (hPrefix : ∀ i ∈ S, ∀ k ≤ n i, |∑ j ∈ range (k + 1), coeff i j| ≤ A i * Real.sqrt (m i))
    (hSupport : ∀ i ∈ S, m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) + 1 ≤ a - ρ)
    (hCenters : ∀ i ∈ S, (1 / 2) * Real.log (m i) = τ + L * (i.2 : ℝ)) :
    ∃ F : Finset (Fin N), (F.card : ℝ) ≤ (4 * w + 4 * ρ + 2) * B.card + 4 * ∑ i ∈ B, W i ∧
      ∀ j ∉ F, ∀ z ∈ closedRealTube (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1) ρ,
        ‖∑ i ∈ S, (Complex.cosh z)⁻¹ *
          (realShiftedBlockPolynomial (coeff i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
          (18 * Real.exp 2) * (cut * (2 * Real.exp L * (1 + 2 / L)) +
            Real.exp (-w) * (2 * Real.exp ((1 / 2 : ℝ) * L) * (1 + 2 / ((1 / 2 : ℝ) * L)))) := by
  let center (i : Bool × ℕ) := (1 / 2) * Real.log (m i)
  let F := smallDeletedBandCells B center W w ρ a N
  refine ⟨F, small_deleted_band_cells_budget B center W hw hρ hW N, ?_⟩
  intro j hj z hz
  have hTube := closed_real_tube_coordinate_bounds hz
  have hx : 0 ≤ z.re := by linarith only [hTube.1, ha, Nat.cast_nonneg (α := ℝ) j.val]
  have hy : |z.im| ≤ 1 / 4 := hTube.2.2.trans hρSmall
  have hDistance := outside_small_deleted_band_tube_distance hw hρ hW hj hz
  have hAway (i : Bool × ℕ) (hi : i ∈ B) : 2 * (w + W i) ≤ |z.re - (τ + L * (i.2 : ℝ))| := by
    rw [← hCenters i (hBS hi)]
    exact hDistance i hi
  have hKernel := lattice_bad_block_kernel_budget S B A W hL hCut hSmall hAmplitude hAway
  have hNorm : ‖∑ i ∈ S, (Complex.cosh z)⁻¹ *
      (realShiftedBlockPolynomial (coeff i) (l i) (n i)).eval₂ Complex.ofRealHom (Complex.tanh z)‖ ≤
      (18 * Real.exp 2) * ∑ i ∈ S, A i * Real.exp (-|z.re - (τ + L * (i.2 : ℝ))|) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hs : m i ≤ (l i : ℝ) ∨ (1 / 2) * Real.log (m i) ≤ z.re := by
      rcases hSupport i hi with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith only [h, hTube.1, Nat.cast_nonneg (α := ℝ) j.val])
    have hh := normalized_real_block_kernel_bound (hm i hi) (hA i hi) (hPrefix i hi) hx hy hs
    rw [hCenters i hi] at hh
    exact hh.trans_eq (by ring)
  exact hNorm.trans (mul_le_mul_of_nonneg_left hKernel (by positivity))

end KacSecondMomentLimitSet
