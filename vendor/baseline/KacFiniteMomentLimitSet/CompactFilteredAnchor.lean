import KacFiniteMomentLimitSet.CompactAnchorBound

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem sqrt_shifted_index_le_product (a v : ℕ) :
    Real.sqrt (((a + v : ℕ) : ℝ) + 1) ≤ ((a : ℝ) + 1) * ((v : ℝ) + 1) := by
  have hA : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hV : 0 ≤ (v : ℝ) := Nat.cast_nonneg v
  have hSum : 1 ≤ (a : ℝ) + (v : ℝ) + 1 := by linarith only [hA, hV]
  have hSqrt : Real.sqrt ((a : ℝ) + (v : ℝ) + 1) ≤ (a : ℝ) + (v : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [hSum], ?_⟩
    nlinarith only [hSum]
  push_cast
  exact hSqrt.trans (by nlinarith only [mul_nonneg hA hV])

theorem filtered_coefficient_anchor_ratio
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n a : ℕ} {B b : ℝ}
    (hB : 0 ≤ B) (hb : 0 < b) (ha : a ≤ n) (haE : a ∉ E) (hAnchor : b ≤ |ξ a|)
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * Real.sqrt ((i : ℝ) + 1)) :
    ∀ v ≤ n - a, |kacEulerEliminate E ξ (a + v) / kacEulerEliminate E ξ a| ≤
      ((B / b) * ((a : ℝ) + 1)) * ((v : ℝ) + 1) ^ (E.card + 1) := by
  classical
  have hξ : ξ a ≠ 0 := abs_pos.mp (hb.trans_le hAnchor)
  intro v hv
  by_cases hIn : a + v ∈ E
  · have hZero : kacEulerEliminate E ξ (a + v) = 0 := by
      rw [kacEulerEliminate, Finset.prod_eq_zero hIn (sub_self _), zero_mul]
    rw [hZero, zero_div, abs_zero]
    positivity
  · have hRaw : |ξ (a + v)| / |ξ a| ≤ (B / b) * (((a : ℝ) + 1) * ((v : ℝ) + 1)) := by
      calc
        _ ≤ (B * Real.sqrt (((a + v : ℕ) : ℝ) + 1)) / |ξ a| :=
          div_le_div_of_nonneg_right (hCoeff (a + v) (by omega) hIn) (abs_nonneg _)
        _ ≤ (B * Real.sqrt (((a + v : ℕ) : ℝ) + 1)) / b :=
          div_le_div_of_nonneg_left (by positivity) hb hAnchor
        _ ≤ (B * (((a : ℝ) + 1) * ((v : ℝ) + 1))) / b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_shifted_index_le_product a v) hB) hb.le
        _ = _ := by ring
    have hFilter := integer_filter_anchor_ratio E haE v
    have hEq : |kacEulerEliminate E ξ (a + v) / kacEulerEliminate E ξ a| =
        |(∏ j ∈ E, (((a + v : ℕ) : ℝ) - (j : ℝ))) / (∏ j ∈ E, ((a : ℝ) - (j : ℝ)))| *
          (|ξ (a + v)| / |ξ a|) := by
      simp only [kacEulerEliminate, abs_div, abs_mul]
      ring
    rw [hEq]
    have h := mul_le_mul hFilter hRaw (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    refine h.trans_eq ?_
    rw [pow_succ]
    ring

set_option maxHeartbeats 2200000 in
theorem compact_root_bound_after_outlier_deletion
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n a : ℕ} {B b c r : ℝ}
    (hB : 0 < B) (hb : 0 < b) (ha : a ≤ n) (haE : a ∉ E) (hAnchor : b ≤ |ξ a|)
    (hc : 0 < c) (hr : 0 < r) (hrR : r < Real.exp (-2 * c))
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * Real.sqrt ((i : ℝ) + 1)) :
    let ℓ := ((Finset.range a).filter (fun i => kacEulerEliminate E ξ i ≠ 0)).card
    let k := E.card + 1
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ (E.card : ℝ) + (ℓ : ℝ) +
      (Real.log ((B / b) * ((a : ℝ) + 1)) + Real.log (k.factorial : ℝ) - (k : ℝ) * Real.log c + c +
        ((ℓ : ℝ) + 1) * (-Real.log (1 - Real.exp (-c)))) / (-Real.log (r / Real.exp (-2 * c))) := by
  classical
  have hξ : ξ a ≠ 0 := abs_pos.mp (hb.trans_le hAnchor)
  have hFilter : (∏ j ∈ E, ((a : ℝ) - (j : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    intro h
    have hEq : a = j := Nat.cast_injective h
    exact haE (hEq ▸ hj)
  have hη : kacEulerEliminate E ξ a ≠ 0 := mul_ne_zero hFilter hξ
  have hC : 0 < (B / b) * ((a : ℝ) + 1) := by positivity
  have hBound := compact_anchor_root_bound ha hη hC hc hr hrR
    (filtered_coefficient_anchor_ratio E ξ hB.le hb ha haE hAnchor hCoeff)
  have hLoss := realRootCount_le_eulerEliminate_add_card E ξ n r ha hξ haE
  have hLossReal := (Nat.cast_le (α := ℝ)).mpr hLoss
  push_cast at hLossReal
  dsimp only at hBound ⊢
  linarith only [hLossReal, hBound]

end KacFiniteMomentLimitSet
