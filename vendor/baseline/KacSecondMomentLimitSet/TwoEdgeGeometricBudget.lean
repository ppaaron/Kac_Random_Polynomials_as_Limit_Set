import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem finite_two_edge_geometric_budget (B : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    (∑ i ∈ range B, q^(min i (B-1-i))) ≤ 2/(1-q) := by
  have hTerm (i : ℕ) : q^(min i (B-1-i)) ≤ q^i+q^(B-1-i) := by
    rcases le_total i (B-1-i) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hq _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hq _)
  have hGeom := summable_geometric_of_lt_one hq hq₁
  have hSum : (∑ i ∈ range B, q^i) ≤ (1-q)⁻¹ := by
    rw [←tsum_geometric_of_lt_one hq hq₁]
    exact hGeom.sum_le_tsum (range B) (fun i hi => pow_nonneg hq _)
  have hReverse : (∑ i ∈ range B, q^(B-1-i)) = ∑ i ∈ range B, q^i := by
    simpa only [Nat.sub_sub] using sum_range_reflect (fun i => q^i) B
  calc
    _ ≤ ∑ i ∈ range B, (q^i+q^(B-1-i)) := sum_le_sum (fun i hi => hTerm i)
    _ = (∑ i ∈ range B, q^i)+(∑ i ∈ range B, q^i) := by rw [sum_add_distrib,hReverse]
    _ ≤ (1-q)⁻¹+(1-q)⁻¹ := add_le_add hSum hSum
    _ = _ := by ring

theorem finite_two_edge_exponential_budget (B : ℕ) {w R : ℝ} (hw : 0 < w) :
    (∑ i ∈ range B, Real.exp (-2*(R+w*(min i (B-1-i) : ℕ)))) ≤
      2*Real.exp (-2*R)/(1-Real.exp (-2*w)) := by
  have hBase : Real.exp (-2*w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hTerm (i : ℕ) : Real.exp (-2*(R+w*(min i (B-1-i) : ℕ))) =
      Real.exp (-2*R)*Real.exp (-2*w)^(min i (B-1-i)) := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    ring
  simp only [hTerm,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (finite_two_edge_geometric_budget B (Real.exp_pos _).le hBase)
    (Real.exp_pos _).le).trans_eq (by ring)

end KacSecondMomentLimitSet
