import KacSecondMomentLimitSet.EndpointPowerLower
import KacSecondMomentLimitSet.SeparatedPowerCoercivity

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators Matrix

namespace KacSecondMomentLimitSet

noncomputable def endpointPowerNode {d : ℕ} (m : ℝ) (c : Fin d → ℝ) (i : Fin d) : ℝ := 1 - c i / m

set_option maxHeartbeats 3000000 in
theorem endpoint_power_nodes_separated {d q : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 ≤ m)
    (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 8 / 5)
    (hOffset : ∀ i j, (1 / (5 * (d : ℝ))) * |(i.val : ℝ) - (j.val : ℝ)| ≤ |c i - c j|)
    (hLower : (q : ℝ) * d ≤ m) (hUpper : m ≤ 2 * (q : ℝ) * d) :
    (∀ i, |endpointPowerNode m c i ^ q| ≤ 1) ∧
      ∀ i j, (1 / (50 * (d : ℝ) ^ 2)) * |(i.val : ℝ) - (j.val : ℝ)| ≤
        |endpointPowerNode m c i ^ q - endpointPowerNode m c j ^ q| := by
  have hmPos : 0 < m := by linarith only [hm]
  have hdPos : 0 < (d : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hd)
  have hBase (i : Fin d) : 0 ≤ endpointPowerNode m c i ∧ endpointPowerNode m c i ≤ 1 := by
    have hh := endpoint_base_power_lower hd hm (hc i).1 (hc i).2 (e := 0) (by simpa using hmPos.le)
    exact ⟨hh.1, hh.2.1⟩
  let b := 1 - (8 / 5 : ℝ) / m
  have hb : 0 ≤ b := (endpoint_base_power_lower hd hm (by norm_num : (0 : ℝ) ≤ 8 / 5)
    le_rfl (e := 0) (by simpa using hmPos.le)).1
  have hbNode (i : Fin d) : b ≤ endpointPowerNode m c i := by
    exact sub_le_sub_left (div_le_div_of_nonneg_right (hc i).2 hmPos.le) 1
  have hBudget : ((q - 1 : ℕ) : ℝ) * d ≤ m :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le q 1)) hdPos.le).trans hLower
  have hbPow : (1 / 5 : ℝ) ≤ b ^ (q - 1) :=
    (endpoint_base_power_lower hd hm (by norm_num : (0 : ℝ) ≤ 8 / 5) le_rfl hBudget).2.2
  have hRatio : 1 / (2 * (d : ℝ)) ≤ (q : ℝ) / m := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * (d : ℝ)) hmPos).mpr
    nlinarith only [hUpper]
  refine ⟨fun i => ?_, ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (hBase i).1 _)]
    exact pow_le_one₀ (hBase i).1 (hBase i).2
  · intro i j
    have hAbs : |endpointPowerNode m c i - endpointPowerNode m c j| = |c i - c j| / m := by
      rw [show endpointPowerNode m c i - endpointPowerNode m c j = -((c i - c j) / m) by
        unfold endpointPowerNode; ring, abs_neg, abs_div, abs_of_pos hmPos]
    have hPower := real_abs_power_difference_lower hb (hbNode i) (hbNode j) q
    have hPowFactor := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbPow (Nat.cast_nonneg q : (0 : ℝ) ≤ q))
      (abs_nonneg (endpointPowerNode m c i - endpointPowerNode m c j))
    calc
      _ = (1 / (2 * (d : ℝ))) * (1 / 5) *
          ((1 / (5 * (d : ℝ))) * |(i.val : ℝ) - (j.val : ℝ)|) := by field_simp [hdPos.ne'] <;> ring
      _ ≤ ((q : ℝ) / m) * (1 / 5) *
          ((1 / (5 * (d : ℝ))) * |(i.val : ℝ) - (j.val : ℝ)|) := by gcongr
      _ ≤ ((q : ℝ) / m) * (1 / 5) * |c i - c j| :=
        mul_le_mul_of_nonneg_left (hOffset i j) (by positivity)
      _ = ((q : ℝ) * (1 / 5)) * |endpointPowerNode m c i - endpointPowerNode m c j| := by rw [hAbs]; ring
      _ ≤ _ := hPowFactor.trans hPower

noncomputable def endpointPowerBlock {d : ℕ} (m : ℝ) (c : Fin d → ℝ) (q i : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun k j => endpointPowerNode m c k ^ (i + q * j.val))

theorem endpointPowerBlock_eq_weightedPowerMatrix {d : ℕ} (m : ℝ) (c : Fin d → ℝ) (q i : ℕ) :
    endpointPowerBlock m c q i = weightedPowerMatrix (fun k => endpointPowerNode m c k ^ q)
      (fun k => endpointPowerNode m c k ^ i) := by
  ext k j
  simp only [endpointPowerBlock, weightedPowerMatrix, Matrix.of_apply, pow_add, pow_mul]

theorem endpoint_power_block_sqNorm_lower {d q : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 ≤ m)
    (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 8 / 5)
    (hOffset : ∀ i j, (1 / (5 * (d : ℝ))) * |(i.val : ℝ) - (j.val : ℝ)| ≤ |c i - c j|)
    (hLower : (q : ℝ) * d ≤ m) (hUpper : m ≤ 2 * (q : ℝ) * d)
    (i : ℕ) (hi : i ≤ q) (u : Fin d → ℝ) :
    ((Real.sqrt (d : ℝ) * ((4 / (1 / (50 * (d : ℝ) ^ 2))) ^ (d - 1) / (1 / 5)))⁻¹) ^ 2 *
        (∑ j, u j ^ 2) ≤ ∑ j, ((endpointPowerBlock m c q i *ᵥ u) j) ^ 2 := by
  have hNode := endpoint_power_nodes_separated hd hm c hc hOffset hLower hUpper
  have hdPos : 0 < (d : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hd)
  have hWeight (k : Fin d) : (1 / 5 : ℝ) ≤ endpointPowerNode m c k ^ i := by
    have hBudget := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hdPos.le).trans hLower
    exact (endpoint_base_power_lower hd hm (hc k).1 (hc k).2 hBudget).2.2
  rw [endpointPowerBlock_eq_weightedPowerMatrix]
  exact weightedPowerMatrix_sqNorm_lower (zero_lt_two.trans_le hd) _ _
    (by positivity : (0 : ℝ) < 1 / (50 * (d : ℝ) ^ 2)) (by norm_num : (0 : ℝ) < 1 / 5)
    hNode.2 hNode.1 hWeight u

end KacSecondMomentLimitSet
