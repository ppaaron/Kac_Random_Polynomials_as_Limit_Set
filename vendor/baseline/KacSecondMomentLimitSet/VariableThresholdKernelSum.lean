import KacSecondMomentLimitSet.KernelThresholdScale
import KacSecondMomentLimitSet.ExponentialLatticeSum
import KacFiniteMomentLimitSet.PolynomialExpDominance

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem variable_threshold_kernel_sum {a : ℝ} (ha : 0 < a) :
    ∃ H₀ K dA : ℝ, 1 ≤ H₀ ∧ 0 < K ∧ 0 < dA ∧
      ∀ H ≥ H₀, ∀ (S : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) (c : ℝ),
        (∀ r ∈ S, H ≤ h r) →
        (∑ r ∈ S, (h r) ^ 2 * Real.exp (-a * h r *
          (1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|))) ≤
            K * Real.exp (-dA * H) := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hLOne : L < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    dsimp only [L]
    linarith only [h]
  let K := 2 * (1 + 4 / (a * L))
  let dA := a * (1 - L) / 2
  obtain ⟨H₀, hH₀, hDom⟩ := KacFiniteMomentLimitSet.exists_exp_dominates_shifted_power
    (by norm_num : (0 : ℝ) ≤ 1) (half_pos ha) 2
  refine ⟨H₀, K, dA, hH₀, by dsimp only [K]; positivity,
    by dsimp only [dA]; exact div_pos (mul_pos ha (sub_pos.mpr hLOne)) (by norm_num), ?_⟩
  intro H hH S h c hMin
  have hHOne : 1 ≤ H := hH₀.trans hH
  have hHPos : 0 < H := zero_lt_one.trans_le hHOne
  let b := a * H / 2
  have hb : 0 < b := by dsimp only [b]; positivity
  have hOne (r : Bool × ℕ) (hr : r ∈ S) :
      (h r) ^ 2 * Real.exp (-a * h r * (1 + |c - (r.2 : ℝ) * L - Real.log (h r)|)) ≤
        Real.exp (-b) * Real.exp (-b * |(c - Real.log H) - L * (r.2 : ℝ)|) := by
    have hhPos : 0 < h r := hHPos.trans_le (hMin r hr)
    have hPoly : (h r) ^ 2 ≤ Real.exp ((a / 2) * h r) := by
      have hPow : (h r) ^ 2 ≤ (1 + h r) ^ 2 :=
        pow_le_pow_left₀ hhPos.le (by linarith) 2
      exact hPow.trans (by simpa only [one_mul] using hDom (h r) (hH.trans (hMin r hr)))
    have hCost := threshold_log_cost_monotone (c := c - (r.2 : ℝ) * L) hHPos (hMin r hr)
    have hBase : h r ≤ h r * (1 + |c - (r.2 : ℝ) * L - Real.log (h r)|) := by
      nlinarith only [mul_nonneg hhPos.le (abs_nonneg (c - (r.2 : ℝ) * L - Real.log (h r)))]
    have hCostA := mul_le_mul_of_nonneg_left hCost ha.le
    have hBaseA := mul_le_mul_of_nonneg_left hBase ha.le
    have hExponent : (a / 2) * h r - a * h r * (1 + |c - (r.2 : ℝ) * L - Real.log (h r)|) ≤
        -b * (1 + |c - (r.2 : ℝ) * L - Real.log H|) := by
      dsimp only [b]
      nlinarith only [hCostA, hBaseA]
    have hAbs : c - (r.2 : ℝ) * L - Real.log H = (c - Real.log H) - L * (r.2 : ℝ) := by ring
    calc
      _ ≤ Real.exp ((a / 2) * h r) *
          Real.exp (-a * h r * (1 + |c - (r.2 : ℝ) * L - Real.log (h r)|)) :=
        mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le
      _ = Real.exp ((a / 2) * h r - a * h r * (1 + |c - (r.2 : ℝ) * L - Real.log (h r)|)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-b * (1 + |c - (r.2 : ℝ) * L - Real.log H|)) := Real.exp_le_exp.mpr hExponent
      _ = Real.exp (-b + (-b * |(c - Real.log H) - L * (r.2 : ℝ)|)) := by rw [hAbs]; congr 1; ring
      _ = _ := Real.exp_add _ _
  have hDen : a * L / 2 ≤ b * L := by
    dsimp only [b]
    nlinarith only [mul_le_mul_of_nonneg_left hHOne (mul_pos ha hL).le]
  have hRest : 1 + 2 / (b * L) ≤ 1 + 4 / (a * L) := by
    calc
      _ ≤ 1 + 2 / (a * L / 2) := by
        have hFrac := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : (0 : ℝ) < a * L / 2) hDen
        linarith only [hFrac]
      _ = _ := by field_simp <;> norm_num
  have hExp : Real.exp (-b) * Real.exp (b * L) = Real.exp (-dA * H) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [b, dA]
    ring
  calc
    _ ≤ ∑ r ∈ S, Real.exp (-b) * Real.exp (-b * |(c - Real.log H) - L * (r.2 : ℝ)|) :=
      Finset.sum_le_sum hOne
    _ = Real.exp (-b) * ∑ r ∈ S, Real.exp (-b * |(c - Real.log H) - L * (r.2 : ℝ)|) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-b) * (2 * Real.exp (b * L) * (1 + 2 / (b * L))) :=
      mul_le_mul_of_nonneg_left (signed_finite_exponential_lattice_sum S hb hL (c - Real.log H)) (Real.exp_pos _).le
    _ = (2 * (1 + 2 / (b * L))) * (Real.exp (-b) * Real.exp (b * L)) := by ring
    _ = (2 * (1 + 2 / (b * L))) * Real.exp (-dA * H) := by rw [hExp]
    _ ≤ K * Real.exp (-dA * H) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRest (by norm_num)) (Real.exp_pos _).le

end KacSecondMomentLimitSet
