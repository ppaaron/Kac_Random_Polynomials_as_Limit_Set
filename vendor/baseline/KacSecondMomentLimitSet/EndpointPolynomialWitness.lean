import KacSecondMomentLimitSet.EndpointDiskPrefixBounds
import KacSecondMomentLimitSet.PolynomialRootAnchorValues
import KacLimitSet2611.ReciprocalPolynomial

set_option autoImplicit false

open Polynomial Metric Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem kacPolynomial_eval₂_complex_sum (ξ : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (kacPolynomial ξ n).eval₂ Complex.ofRealHom z = ∑ j ∈ range (n + 1), (ξ j : ℂ) * z ^ j := by
  simp only [kacPolynomial, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, Complex.ofRealHom_eq_coe]

theorem ordinary_endpoint_polynomial_disk_bound (ξ : ℕ → ℝ) (n : ℕ) {m H : ℝ}
    (hm : 2 ≤ m) (hH : 0 ≤ H) (hPrefix : ∀ k ≤ n + 1, |∑ j ∈ range k, ξ j| ≤ H)
    {z : ℂ} (hz : z ∈ closedBall (((1 - 2 / m : ℝ) : ℂ)) ((3 / 2) / m)) :
    ‖(kacPolynomial ξ n).eval₂ Complex.ofRealHom z‖ ≤ 8 * H := by
  rw [kacPolynomial_eval₂_complex_sum]
  apply ordinary_endpoint_disk_prefix_bound hm hH _ hz
  intro k hk
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact hPrefix (k + 1) (Nat.succ_le_succ hk)

theorem terminal_endpoint_polynomial_disk_bound (ξ : ℕ → ℝ) (n : ℕ) {m H : ℝ}
    (hm : 1 ≤ m) (hH : 0 ≤ H) (hn : (n : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n + 1, |∑ j ∈ range k, ξ j| ≤ H)
    {z : ℂ} (hz : z ∈ closedBall (((1 - 1 / m : ℝ) : ℂ)) ((3 / 2) / m)) :
    ‖(kacPolynomial ξ n).eval₂ Complex.ofRealHom z‖ ≤ 6 * Real.exp 1 * H := by
  rw [kacPolynomial_eval₂_complex_sum]
  apply terminal_endpoint_disk_prefix_bound hm hH hn _ hz
  intro k hk
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact hPrefix (k + 1) (Nat.succ_le_succ hk)

theorem ordinary_endpoint_roots_force_anchor_values (ξ : ℕ → ℝ) (n h : ℕ) {m H : ℝ}
    (hm : 2 ≤ m) (hH : 0 ≤ H) (hPrefix : ∀ k ≤ n + 1, |∑ j ∈ range k, ξ j| ≤ H)
    (hRoots : h ≤ realRootCount (kacPolynomial ξ n) (Icc (1 - 2 / m) (1 - 1 / m))) :
    ∀ t ∈ Icc (1 - 2 / m) (1 - 1 / m), |kacEval ξ n t| ≤ (8 * H) * (2 / 3 : ℝ) ^ h := by
  have hmPos : 0 < m := by linarith only [hm]
  have hInterval : 1 - 2 / m + 1 / m = 1 - 1 / m := by ring
  have hRatio : (1 / m) / ((3 / 2) / m) = (2 / 3 : ℝ) := by field_simp
  have hRadius : 1 / m < (3 / 2 : ℝ) / m := (div_lt_div_iff_of_pos_right hmPos).mpr (by norm_num)
  have hRoots' : h ≤ realRootCount (kacPolynomial ξ n) (Icc (1 - 2 / m) (1 - 2 / m + 1 / m)) := by
    rwa [hInterval]
  have hh := polynomial_root_card_forces_small_anchors (kacPolynomial ξ n) h (by positivity : (0 : ℝ) ≤ 1 / m)
    hRadius (by positivity : (0 : ℝ) ≤ 8 * H)
    (fun z hz => ordinary_endpoint_polynomial_disk_bound ξ n hm hH hPrefix (sphere_subset_closedBall hz)) hRoots'
  simpa only [hInterval, hRatio, kacPolynomial_eval] using hh

theorem terminal_endpoint_roots_force_anchor_values (ξ : ℕ → ℝ) (n h : ℕ) {m H : ℝ}
    (hm : 1 ≤ m) (hH : 0 ≤ H) (hn : (n : ℝ) ≤ 2 * m)
    (hPrefix : ∀ k ≤ n + 1, |∑ j ∈ range k, ξ j| ≤ H)
    (hRoots : h ≤ realRootCount (kacPolynomial ξ n) (Icc (1 - 1 / m) 1)) :
    ∀ t ∈ Icc (1 - 1 / m) 1, |kacEval ξ n t| ≤ (6 * Real.exp 1 * H) * (2 / 3 : ℝ) ^ h := by
  have hmPos : 0 < m := zero_lt_one.trans_le hm
  have hInterval : 1 - 1 / m + 1 / m = (1 : ℝ) := by ring
  have hRatio : (1 / m) / ((3 / 2) / m) = (2 / 3 : ℝ) := by field_simp
  have hRadius : 1 / m < (3 / 2 : ℝ) / m := (div_lt_div_iff_of_pos_right hmPos).mpr (by norm_num)
  have hRoots' : h ≤ realRootCount (kacPolynomial ξ n) (Icc (1 - 1 / m) (1 - 1 / m + 1 / m)) := by
    rwa [hInterval]
  have hh := polynomial_root_card_forces_small_anchors (kacPolynomial ξ n) h (by positivity : (0 : ℝ) ≤ 1 / m)
    hRadius (by positivity : (0 : ℝ) ≤ 6 * Real.exp 1 * H)
    (fun z hz => terminal_endpoint_polynomial_disk_bound ξ n hm hH hn hPrefix (sphere_subset_closedBall hz)) hRoots'
  simpa only [hInterval, hRatio, kacPolynomial_eval] using hh

end KacSecondMomentLimitSet
