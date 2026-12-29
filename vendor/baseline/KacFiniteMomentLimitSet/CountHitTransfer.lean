import Mathlib

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem neighborhood_hit_of_two_count_errors
    {E C G T L c δ : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hTL : T ≤ L)
    (hEdge : |E - C| ≤ (δ / 3) * T) (hCore : |C - G| ≤ (δ / 3) * T)
    (hHit : |G / L - c| < δ / 3) : |E / L - c| < δ := by
  have hDiff : |E / L - G / L| ≤ 2 * δ / 3 := by
    rw [← sub_div, abs_div, abs_of_pos hL]
    apply (div_le_iff₀ hL).mpr
    have hTriangle := abs_sub_le E C G
    have hMul := mul_le_mul_of_nonneg_left hTL (show 0 ≤ 2 * δ / 3 by positivity)
    linarith only [hTriangle, hEdge, hCore, hMul]
  have hTriangle := abs_sub_le (E / L) (G / L) c
  linarith only [hTriangle, hDiff, hHit]

end KacFiniteMomentLimitSet
