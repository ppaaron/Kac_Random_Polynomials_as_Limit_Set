import KacChapterSeven.OriginDeletion
import KacFiniteMomentLimitSet.CompactSignedRootBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem origin_anchor_ratio
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n a : ℕ} {B b : ℝ}
    (hB : 0 ≤ B) (hb : 0 < b) (ha : a ≤ n) (haE : a ∉ E) (hAnchor : b ≤ |ξ a|)
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * ((i : ℝ) + 1)^2) :
    ∀ v ≤ n - a, |kacEulerEliminate E ξ (a + v) / kacEulerEliminate E ξ a| ≤
      ((B / b) * ((a : ℝ) + 1)^2) * ((v : ℝ) + 1) ^ (E.card + 2) := by
  classical
  have hξ : ξ a ≠ 0 := abs_pos.mp (hb.trans_le hAnchor)
  intro v hv
  by_cases hIn : a + v ∈ E
  · have hZero : kacEulerEliminate E ξ (a + v) = 0 := by
      rw [kacEulerEliminate, Finset.prod_eq_zero hIn (sub_self _), zero_mul]
    rw [hZero, zero_div, abs_zero]
    positivity
  · have hRaw : |ξ (a + v)| / |ξ a| ≤ (B / b) * (((a : ℝ) + 1) * ((v : ℝ) + 1))^2 := by
      calc
        _ ≤ (B * (((a + v : ℕ) : ℝ) + 1)^2) / |ξ a| :=
          div_le_div_of_nonneg_right (hCoeff (a + v) (by omega) hIn) (abs_nonneg _)
        _ ≤ (B * (((a + v : ℕ) : ℝ) + 1)^2) / b :=
          div_le_div_of_nonneg_left (by positivity) hb hAnchor
        _ ≤ (B * (((a : ℝ) + 1) * ((v : ℝ) + 1))^2) / b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
            gcongr
            push_cast
            nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) v)]) hB) hb.le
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
    rw [pow_add,add_comm (1:ℝ) (v:ℝ)]
    ring

set_option maxHeartbeats 2200000 in
theorem origin_deleted_bound
    (E : Finset ℕ) (ξ : ℕ → ℝ) {n a : ℕ} {B b c r : ℝ}
    (hB : 0 < B) (hb : 0 < b) (ha : a ≤ n) (haE : a ∉ E) (hAnchor : b ≤ |ξ a|)
    (hc : 0 < c) (hr : 0 < r) (hrR : r < Real.exp (-2 * c))
    (hCoeff : ∀ i ≤ n, i ∉ E → |ξ i| ≤ B * ((i : ℝ) + 1)^2) :
    let ℓ := ((Finset.range a).filter (fun i => kacEulerEliminate E ξ i ≠ 0)).card
    let k := E.card + 2
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ (E.card : ℝ) + (ℓ : ℝ) +
      (Real.log ((B / b) * ((a : ℝ) + 1)^2) + Real.log (k.factorial : ℝ) - (k : ℝ) * Real.log c + c +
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
  have hC : 0 < (B / b) * ((a : ℝ) + 1)^2 := by positivity
  have hBound := compact_anchor_root_bound ha hη hC hc hr hrR
    (origin_anchor_ratio E ξ hB.le hb ha haE hAnchor hCoeff)
  have hLoss := realRootCount_le_eulerEliminate_add_card E ξ n r ha hξ haE
  have hLossReal := (Nat.cast_le (α := ℝ)).mpr hLoss
  push_cast at hLossReal
  dsimp only at hBound ⊢
  linarith only [hLossReal, hBound]

end KacChapterSeven
