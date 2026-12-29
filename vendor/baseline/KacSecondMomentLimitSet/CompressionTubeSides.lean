import KacSecondMomentLimitSet.CompressionBandWidths
import KacFiniteMomentLimitSet.SparseFixedGridCover
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Set Metric KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem closed_real_tube_coordinate_bounds {a b ρ : ℝ} {z : ℂ}
    (hz : z ∈ closedRealTube a b ρ) : a - ρ ≤ z.re ∧ z.re ≤ b + ρ ∧ |z.im| ≤ ρ := by
  obtain ⟨x, hx, hNorm⟩ := hz
  have hRe := (Complex.abs_re_le_norm (z - (x : ℂ))).trans hNorm
  have hIm := (Complex.abs_im_le_norm (z - (x : ℂ))).trans hNorm
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hRe hIm
  have hAbs := abs_le.mp hRe
  exact ⟨by linarith only [hx.1, hAbs.1], by linarith only [hx.2, hAbs.2], hIm⟩

theorem interval_outside_padded_band_sides {a b τ Llo Lhi ρ : ℝ}
    (hab : a ≤ b) (hLlo : 0 ≤ Llo) (hLhi : 0 ≤ Lhi) (hρ : 0 ≤ ρ)
    (hAvoid : ∀ x ∈ Icc a b, x ∉ Icc (τ - Llo - 2 * ρ) (τ + Lhi + 2 * ρ)) :
    (∀ z ∈ closedRealTube a b ρ, Llo ≤ τ - z.re ∧ 0 ≤ τ - z.re) ∨
      (∀ z ∈ closedRealTube a b ρ, Lhi ≤ z.re - τ ∧ 0 ≤ z.re - τ) := by
  have hlh : τ - Llo - 2 * ρ ≤ τ + Lhi + 2 * ρ := by linarith only [hLlo, hLhi, hρ]
  have hSides := continuous_interval_avoids_band (f := fun x : ℝ => x) hab hlh continuous_id.continuousOn hAvoid
  rcases hSides with hLeft | hRight
  · left
    have hb := hLeft b ⟨hab, le_rfl⟩
    intro z hz
    have hTube := closed_real_tube_coordinate_bounds hz
    exact ⟨by linarith only [hb, hTube.2.1, hρ], by linarith only [hb, hTube.2.1, hρ, hLlo]⟩
  · right
    have ha := hRight a ⟨le_rfl, hab⟩
    intro z hz
    have hTube := closed_real_tube_coordinate_bounds hz
    exact ⟨by linarith only [ha, hTube.1, hρ], by linarith only [ha, hTube.1, hρ, hLhi]⟩

theorem compression_band_widths_nonnegative {q : ℕ} {C ω w : ℝ} (hω : 0 ≤ ω) (hw : 0 ≤ w) :
    0 ≤ shallowCompressionWidth ω w ∧ 0 ≤ deepCompressionWidth q C ω w := by
  have hLog : 0 ≤ Real.log (1 + ω + w) := Real.log_nonneg (by linarith only [hω, hw])
  have hDeep : 1 ≤ deepCompressionWidth q C ω w := le_max_left _ _
  dsimp only [shallowCompressionWidth]
  exact ⟨by linarith only [hLog], by linarith only [hDeep]⟩

end KacSecondMomentLimitSet
