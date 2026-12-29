import KacFiniteMomentLimitSet.CompactEulerRatios
import KacFiniteMomentLimitSet.CompactEnvelopeBounds

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1800000 in
theorem compact_anchor_root_bound
    {ξ : ℕ → ℝ} {n a k : ℕ} {C c r : ℝ}
    (ha : a ≤ n) (hξ : ξ a ≠ 0) (hC : 0 < C) (hc : 0 < c)
    (hr : 0 < r) (hrR : r < Real.exp (-2 * c))
    (hRatio : ∀ v ≤ n - a, |ξ (a + v) / ξ a| ≤ C * ((v : ℝ) + 1) ^ k) :
    let ℓ := ((Finset.range a).filter (fun i => ξ i ≠ 0)).card
    (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ (ℓ : ℝ) +
      (Real.log C + Real.log (k.factorial : ℝ) - (k : ℝ) * Real.log c + c +
        ((ℓ : ℝ) + 1) * (-Real.log (1 - Real.exp (-c)))) / (-Real.log (r / Real.exp (-2 * c))) := by
  classical
  let S := (Finset.range a).filter (fun i => ξ i ≠ 0)
  let η := kacEulerEliminate S ξ
  let ζ (v : ℕ) := η (a + v) / η a
  have hS (j : ℕ) (hj : j ∈ S) : j < a := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have haS : a ∉ S := fun h => (lt_irrefl a) (hS a h)
  have hProd (v : ℕ) : 0 < ∏ j ∈ S, (((a + v : ℕ) : ℝ) - (j : ℝ)) := by
    apply Finset.prod_pos
    intro j hj
    exact sub_pos.mpr (Nat.cast_lt.mpr ((hS j hj).trans_le (Nat.le_add_right _ _)))
  have hη : η a ≠ 0 := by
    have h := hProd 0
    simp only [Nat.add_zero] at h
    exact mul_ne_zero h.ne' hξ
  have hζ : ζ 0 = 1 := by simp [ζ, hη]
  have hLower (j : ℕ) (hj : j < a) : η j = 0 := by
    by_cases hz : ξ j = 0
    · simp [η, kacEulerEliminate, hz]
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hz⟩
    have hZero : (∏ i ∈ S, ((j : ℝ) - (i : ℝ))) = 0 := Finset.prod_eq_zero hjS (sub_self _)
    simp [η, kacEulerEliminate, hZero]
  have hηP : kacPolynomial η n ≠ 0 := by
    intro h
    exact hη ((kacPolynomial_eq_zero_iff _ _).mp h a ha)
  have hζP := kacPolynomial_ne_zero_of_constant (ξ := ζ) (by rw [hζ]; norm_num) (n - a)
  have hEval (x : ℝ) : kacEval η n x = x ^ a * (η a * kacEval ζ (n - a) x) := by
    rw [kacEval_factor_first_power ha hLower]
    congr 1
    unfold kacEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    congr 1
    dsimp only [ζ]
    field_simp
  have hSame : realRootCount (kacPolynomial η n) (Ioc 0 r) =
      realRootCount (kacPolynomial ζ (n - a)) (Ioc 0 r) := by
    rw [realRootCount_eq_ncard_kacEval_of_ne_zero hηP, realRootCount_eq_ncard_kacEval_of_ne_zero hζP]
    congr 1
    ext x
    change (x ∈ Ioc 0 r ∧ kacEval η n x = 0) ↔ _
    rw [hEval]
    constructor
    · rintro ⟨hx, hz⟩
      exact ⟨hx, (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx.1.ne'))).resolve_left hη⟩
    · rintro ⟨hx, hz⟩
      simp [hx, hz]
  have hCoeff (v : ℕ) (hv : v ≤ n - a) :
      |ζ v| ≤ C * ((v : ℝ) + 1) ^ k * ((v + S.card).choose S.card : ℝ) := by
    have hDen := hProd 0
    simp only [Nat.add_zero] at hDen
    simp only [ζ, η, kacEulerEliminate, abs_div, abs_mul, abs_of_pos (hProd v), abs_of_pos hDen]
    rw [mul_div_mul_comm, mul_comm]
    have hRaw : |ξ (a + v)| / |ξ a| ≤ C * ((v : ℝ) + 1) ^ k := by
      simpa only [abs_div] using hRatio v hv
    exact mul_le_mul hRaw (compact_euler_weight_ratio_le_choose hS v)
      (div_nonneg (Finset.prod_nonneg (fun j hj =>
        sub_nonneg.mpr (Nat.cast_le.mpr ((hS j hj).le.trans (Nat.le_add_right _ _))))) hDen.le)
      (by positivity)
  have hNorm := compact_root_bound_from_coefficient_envelope hζ hC hc hr hrR hCoeff
  have hLoss := realRootCount_le_eulerEliminate_add_card S ξ n r ha hξ haS
  rw [← hSame] at hNorm
  have hLossReal := (Nat.cast_le (α := ℝ)).mpr hLoss
  push_cast at hLossReal
  change (realRootCount (kacPolynomial ξ n) (Ioc 0 r) : ℝ) ≤ (S.card : ℝ) + _
  linarith only [hLossReal, hNorm]

end KacFiniteMomentLimitSet
