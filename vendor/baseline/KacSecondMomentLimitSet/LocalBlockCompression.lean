import KacSecondMomentLimitSet.RealBlockTaylor
import KacSecondMomentLimitSet.CompressionTailDecay
import KacSecondMomentLimitSet.CompressionTubeSides

set_option autoImplicit false

open Polynomial Metric Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 1000000 in
theorem real_block_compression_on_interval {a : ℕ → ℝ} {l n : ℕ} {m A ω w ρ c d : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hω : 0 ≤ ω) (hAω : A ≤ Real.exp ω)
    (hw : 0 ≤ w) (hρ : 0 ≤ ρ) (hcd : c ≤ d) (q : ℕ)
    (hDegree : ((l + n : ℕ) : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n, |∑ j ∈ range (k + 1), a j| ≤ A * Real.sqrt m)
    (hSupport : m ≤ (l : ℝ) ∨ (1 / 2) * Real.log m + 1 ≤ c - ρ)
    (hAvoid : ∀ x ∈ Icc c d, x ∉ Icc
      ((1 / 2) * Real.log m - shallowCompressionWidth ω w - 2 * ρ)
      ((1 / 2) * Real.log m + deepCompressionWidth q (blockTaylorConstant q) ω w + 2 * ρ)) :
    ∃ P : ℝ[X], P.natDegree ≤ q ∧ ∀ z ∈ closedRealTube c d ρ,
      0 ≤ z.re → |z.im| ≤ 1 / 4 →
      ‖(Complex.cosh z)⁻¹ * ((realShiftedBlockPolynomial a l n).eval₂ Complex.ofRealHom (Complex.tanh z) -
        P.eval₂ Complex.ofRealHom (Complex.tanh z))‖ ≤
        Real.exp (-w) * Real.exp (-|z.re - (1 / 2) * Real.log m|) := by
  have hWidths := compression_band_widths_nonnegative (q := q) (C := blockTaylorConstant q) hω hw
  have hSides := interval_outside_padded_band_sides hcd hWidths.1 hWidths.2 hρ hAvoid
  rcases hSides with hShallow | hDeep
  · refine ⟨0, by simp, ?_⟩
    intro z hz hx hy
    have hSide := hShallow z hz
    have hLow : m ≤ (l : ℝ) := by
      rcases hSupport with hLow | hPrefixBelow
      · exact hLow
      · have hTube := closed_real_tube_coordinate_bounds hz
        exfalso
        linarith only [hPrefixBelow, hTube.1, hSide.2]
    simp only [eval₂_zero, sub_zero]
    have hBound := real_block_shallow_abel_bound hm hA hLow hPrefix hx hy
    have hAmp : 18 * A * Real.exp (((1 / 2) * Real.log m - z.re) -
        Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4) ≤
        18 * Real.exp (ω + ((1 / 2) * Real.log m - z.re) -
          Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4) := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAω (by norm_num : (0 : ℝ) ≤ 18))
        (Real.exp_pos (((1 / 2) * Real.log m - z.re) -
          Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4)).le
      refine hh.trans_eq ?_
      rw [show ω + ((1 / 2) * Real.log m - z.re) - Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4 =
        ω + (((1 / 2) * Real.log m - z.re) - Real.exp (2 * ((1 / 2) * Real.log m - z.re)) / 4) by ring, Real.exp_add]
      ring
    have hDecay := shallow_compression_tail_decay hω hw hSide.1
    have hAbs : |z.re - (1 / 2) * Real.log m| = (1 / 2) * Real.log m - z.re := by
      rw [abs_of_nonpos (by linarith only [hSide.2])]
      ring
    rw [hAbs]
    exact hBound.trans (hAmp.trans hDecay)
  · obtain ⟨P, hPdegree, hP⟩ := real_block_deep_taylor_bound hm hA hDegree hPrefix q
    refine ⟨P, hPdegree, ?_⟩
    intro z hz hx hy
    have hSide := hDeep z hz
    have hHeight : 1 ≤ z.re - (1 / 2) * Real.log m :=
      (le_max_left _ _).trans hSide.1
    have hBound := hP z hx hy hHeight
    have hAmp : blockTaylorConstant q * A * Real.exp (-(2 * (q : ℝ) + 3) * (z.re - (1 / 2) * Real.log m)) ≤
        blockTaylorConstant q * Real.exp ω * Real.exp (-(2 * (q : ℝ) + 3) * (z.re - (1 / 2) * Real.log m)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAω
        (zero_le_one.trans (blockTaylorConstant_ge_one q))) (Real.exp_pos _).le
    have hDecay := deep_compression_tail_decay (blockTaylorConstant_ge_one q) hSide.1
    rw [abs_of_nonneg hSide.2]
    exact hBound.trans (hAmp.trans hDecay)

end KacSecondMomentLimitSet
