import KacLimitSet2611.AnalyticDiskZeroBound
import KacLimitSet2611.RootCounts
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option autoImplicit false

open Polynomial Metric Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem polynomial_root_card_forces_small_anchors (P : ℝ[X]) (h : ℕ) {a r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 ≤ M)
    (hNorm : ∀ z ∈ sphere (a : ℂ) R, ‖P.eval₂ Complex.ofRealHom z‖ ≤ M)
    (hRoots : h ≤ realRootCount P (Icc a (a + r))) :
    ∀ t ∈ Icc a (a + r), |P.eval t| ≤ M * (r / R) ^ h := by
  classical
  let S := P.roots.toFinset.filter (fun x => x ∈ Icc a (a + r))
  let U := S.image (fun x => x - a)
  let L := U.sort (· ≤ ·)
  let f (z : ℂ) := P.eval₂ Complex.ofRealHom ((a : ℂ) + z)
  have hR : 0 < R := hr.trans_lt hrR
  have hAnalytic : AnalyticOnNhd ℂ f (closedBall 0 R) := by
    intro z _hz
    have hArg : AnalyticAt ℂ (fun w : ℂ => (a : ℂ) + w) z := analyticAt_const.add analyticAt_id
    simpa only [f, Polynomial.aeval_def] using hArg.aeval_polynomial P
  have hCircle (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖f z‖ ≤ M := by
    apply hNorm ((a : ℂ) + z)
    simpa only [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have hLength : L.length = S.card := by
    dsimp only [L, U]
    rw [Finset.length_sort]
    exact Finset.card_image_of_injective S (fun (x y : ℝ) (hxy : x - a = y - a) => by linarith only [hxy])
  have hZeros : ∀ x ∈ L, x ∈ Icc 0 r ∧ f (x : ℂ) = 0 := by
    intro x hx
    have hxU : x ∈ U := (Finset.mem_sort _).mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxU
    have hyData := mem_filter.mp hy
    have hyRoot : P.eval y = 0 := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hyData.1)
    refine ⟨⟨by linarith only [hyData.2.1], by linarith only [hyData.2.2]⟩, ?_⟩
    have hArg : (a : ℂ) + ((y - a : ℝ) : ℂ) = (y : ℂ) := by push_cast; ring
    dsimp only [f]
    rw [hArg, show (y : ℂ) = Complex.ofRealHom y from rfl, Polynomial.eval₂_at_apply, hyRoot, map_zero]
  intro t ht
  have htShift : t - a ∈ Icc 0 r := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hSmall := analytic_disk_real_zero_list_bound hr hrR hAnalytic hCircle (U.sort_nodup _) hZeros htShift
  have hArg : (a : ℂ) + ((t - a : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
  have hValue : ‖f ((t - a : ℝ) : ℂ)‖ = |P.eval t| := by
    dsimp only [f]
    rw [hArg, show (t : ℂ) = Complex.ofRealHom t from rfl, Polynomial.eval₂_at_apply]
    exact Complex.norm_real _
  rw [hValue, hLength] at hSmall
  have hCountEq : realRootCount P (Icc a (a + r)) = S.card := by
    unfold realRootCount
    congr 1
    ext x
    simp only [S, Finset.mem_filter]
  have hCard : h ≤ S.card := hRoots.trans_eq hCountEq
  exact hSmall.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (div_nonneg hr hR.le) ((div_le_one hR).mpr hrR.le) hCard) hM)

end KacSecondMomentLimitSet
