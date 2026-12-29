import KacFiniteMomentLimitSet.GeometricBlockWeights
import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1000000 in
theorem eventually_block_label_weight_sum {A Λ : ℝ} (hA : 0 < A) (hGap : Λ < A) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (h : ℝ) (d N u : ℕ), H ≤ h → (d : ℝ) ≤ h →
      (∑ v : Fin d × Fin N, Real.exp (-(A * (h + 1 + |(v.2.val : ℝ) - (u : ℝ)|)))) ≤
        Real.exp (-(Λ * h)) := by
  let K := Real.exp (-A) * (1 + 2 / A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨H, hH, hDom⟩ := exists_exp_dominates_shifted_power hK (sub_pos.mpr hGap) 1
  refine ⟨H, hH, ?_⟩
  intro h d N u hLarge hD
  have hh : 1 ≤ h := hH.trans hLarge
  have hGeo : (∑ k : Fin N, Real.exp (-A * |(k.val : ℝ) - (u : ℝ)|)) ≤ 1 + 2 / A := by
    have h := finite_exponential_distance_sum (Finset.range N) u hA
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (-A * |(u : ℝ) - (k : ℝ)|)) N] at h
    simpa only [abs_sub_comm] using h
  have hEq (k : Fin N) : Real.exp (-(A * (h + 1 + |(k.val : ℝ) - (u : ℝ)|))) =
      (Real.exp (-A * h) * Real.exp (-A)) * Real.exp (-A * |(k.val : ℝ) - (u : ℝ)|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hInner : (∑ k : Fin N, Real.exp (-(A * (h + 1 + |(k.val : ℝ) - (u : ℝ)|)))) ≤
      Real.exp (-A * h) * K := by
    simp_rw [hEq]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hGeo (by positivity)).trans_eq (by dsimp only [K]; ring)
  calc
    _ = ∑ _q : Fin d, ∑ k : Fin N, Real.exp (-(A * (h + 1 + |(k.val : ℝ) - (u : ℝ)|))) :=
      Fintype.sum_prod_type _
    _ ≤ ∑ _q : Fin d, Real.exp (-A * h) * K := Finset.sum_le_sum (fun _ _ => hInner)
    _ = (d : ℝ) * (Real.exp (-A * h) * K) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (K * (1 + h)) * Real.exp (-A * h) := by
      have hNonneg := Real.exp_pos (-A * h)
      have hDH : (d : ℝ) ≤ 1 + h := by linarith only [hD]
      exact (mul_le_mul_of_nonneg_right hDH (mul_nonneg hNonneg.le hK)).trans_eq (by ring)
    _ ≤ Real.exp ((A - Λ) * h) * Real.exp (-A * h) :=
      mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hDom h hLarge) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
