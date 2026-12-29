import KacSecondMomentLimitSet.EndpointSmallBoxBudget
import KacSecondMomentLimitSet.EndpointPrefixHeight
import KacSecondMomentLimitSet.SecondMomentEndpointStripTail

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 3000000 in
theorem endpoint_small_box_normalized_radius_bound {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {d m₀ m h : ℕ} (hd : 2 ≤ d) (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hBudget : 4 * d ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) (hRadius : ε ≤ Real.sqrt (m : ℝ) * Real.exp (-(endpointDecayRate * (h : ℝ)))) :
    endpointEvaluationSmallBoxBound r p d m ε ≤ Real.exp (1 / 2) *
      ((40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p) *
        (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) *
          (1 / Real.sqrt (m₀ : ℝ) + Real.exp (-(endpointDecayRate * (h : ℝ))))) ^ d := by
  have hmRoot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hm₀.trans_le hm))
  have hm₀Root : 0 < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm₀)
  have hInv := one_div_le_one_div_of_le hm₀Root (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm))
  have hNormalized : (1 + ε) / Real.sqrt (m : ℝ) ≤
      1 / Real.sqrt (m₀ : ℝ) + Real.exp (-(endpointDecayRate * (h : ℝ))) := by
    calc
      _ ≤ (1 + Real.sqrt (m : ℝ) * Real.exp (-(endpointDecayRate * (h : ℝ)))) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl hRadius) hmRoot.le
      _ = 1 / Real.sqrt (m : ℝ) + Real.exp (-(endpointDecayRate * (h : ℝ))) := by field_simp [hmRoot.ne']
      _ ≤ _ := add_le_add hInv le_rfl
  have hGap : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  apply (endpoint_small_box_bound_simplified hr hp hd hBudget hε).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hNormalized (by positivity)) d) (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
theorem endpoint_strip_height_budget {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (b S d h : ℕ) (hSb : S ≤ b) (hd : 2 ≤ d) (hMin : 4 * d ≤ 2 ^ (b - S)) :
    endpointStripOnPrefixBound r p b S d h (2 * endpointPrefixHeight (2 ^ (b - S)) h) ≤
      ((S : ℝ) + 1) * Real.exp (1 / 2) *
        ((40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p) *
          (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) *
            (1 / Real.sqrt ((2 ^ (b - S) : ℕ) : ℝ) + Real.exp (-(endpointDecayRate * (h : ℝ))))) ^ d := by
  let m₀ := (2 : ℕ) ^ (b - S)
  let H := endpointPrefixHeight m₀ h
  let B := Real.exp (1 / 2) *
    ((40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p) *
      (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) *
        (1 / Real.sqrt (m₀ : ℝ) + Real.exp (-(endpointDecayRate * (h : ℝ))))) ^ d
  have hm₀ : 0 < m₀ := by dsimp only [m₀]; positivity
  have hH : 0 < H := endpointPrefixHeight_pos hm₀ h
  have hScale (s : ℕ) (hs : s ≤ S) : m₀ ≤ 2 ^ (b - s) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
  have hFull : m₀ ≤ 2 ^ b := by simpa only [Nat.sub_zero] using hScale 0 (Nat.zero_le S)
  have hTerm : endpointEvaluationSmallBoxBound r p d (2 ^ b) ((6 * Real.exp 1 * (2 * H)) * (2 / 3 : ℝ) ^ h) ≤ B :=
    endpoint_small_box_normalized_radius_bound hr hp hd hm₀ hFull (hMin.trans hFull) (by positivity)
      (endpoint_height_anchor_radius_bound hFull h).2
  have hOrd (s : ℕ) (hs : s ∈ range S) :
      endpointEvaluationSmallBoxBound r p d (2 ^ (b - s)) ((8 * (2 * H)) * (2 / 3 : ℝ) ^ h) ≤ B :=
    endpoint_small_box_normalized_radius_bound hr hp hd hm₀ (hScale s (Finset.mem_range.mp hs).le)
      (hMin.trans (hScale s (Finset.mem_range.mp hs).le)) (by positivity)
      (endpoint_height_anchor_radius_bound (hScale s (Finset.mem_range.mp hs).le) h).1
  have hSum : (∑ s ∈ range S, endpointEvaluationSmallBoxBound r p d (2 ^ (b - s)) ((8 * (2 * H)) * (2 / 3 : ℝ) ^ h)) ≤
      (S : ℝ) * B := (sum_le_sum hOrd).trans_eq (by simp)
  exact (add_le_add hTerm hSum).trans_eq (by dsimp only [B]; ring)

end KacSecondMomentLimitSet
