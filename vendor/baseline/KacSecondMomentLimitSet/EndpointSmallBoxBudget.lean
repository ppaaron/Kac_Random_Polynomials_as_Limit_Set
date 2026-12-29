import KacSecondMomentLimitSet.EndpointCoercivityGrowth
import KacSecondMomentLimitSet.SecondMomentEndpointRootTail

set_option autoImplicit false

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 5000000 in
theorem endpoint_small_box_base_bound {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {d m : ℕ} (hd : 2 ≤ d) (hm : 4 * d ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    (20 / (1 - Real.exp (-(1 / 4 : ℝ)))) *
        (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) /
          Real.sqrt (((m / (2 * d) : ℕ) : ℝ) * p) ≤
      (40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p) *
        (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) * ((1 + ε) / Real.sqrt (m : ℝ)) := by
  let K := 20 / (1 - Real.exp (-(1 / 4 : ℝ)))
  let L := max 1 r⁻¹
  let E := Real.exp (205 * (d : ℝ) ^ 3)
  let b := m / (2 * d)
  have hGap : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hK : 0 < K := div_pos (by norm_num) hGap
  have hdPos : 0 < d := zero_lt_two.trans_le hd
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmPos : 0 < m := by omega
  have hmRoot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmPos)
  have hpRoot : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hb : 0 < b := by
    have hh : 2 ≤ m / (2 * d) := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr (by nlinarith only [hm])
    exact zero_lt_two.trans_le hh
  have hbReal : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hDen : 0 < Real.sqrt ((b : ℝ) * p) := Real.sqrt_pos.mpr (mul_pos hbReal hp)
  have hWidth := (endpointEvenBlockWidth_budget hd hm).2.2
  have hWidthReal : (m : ℝ) ≤ 4 * (b : ℝ) * d := by
    dsimp only [endpointEvenBlockWidth] at hWidth
    have hh : m ≤ 4 * b * d := by dsimp only [b]; nlinarith only [hWidth]
    exact_mod_cast hh
  have hScale : Real.sqrt (m : ℝ) * Real.sqrt p ≤
      2 * Real.sqrt (d : ℝ) * Real.sqrt ((b : ℝ) * p) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hp.le,
      Real.sq_sqrt hdNonneg, Real.sq_sqrt (mul_nonneg hbReal.le hp.le)]
    have hh := mul_le_mul_of_nonneg_right hWidthReal hp.le
    nlinarith only [hh]
  have hInv : 1 / Real.sqrt ((b : ℝ) * p) ≤
      (2 * Real.sqrt (d : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt p) := by
    apply (div_le_div_iff₀ hDen (mul_pos hmRoot hpRoot)).mpr
    simpa only [one_mul] using hScale
  have hS := endpointEvaluationCoercivity_pos hdPos
  have hInvS : (endpointEvaluationCoercivity d)⁻¹ ≤ E := endpointEvaluationCoercivity_inv_le_exp_cube (by omega)
  have hRoot : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨hdNonneg, by nlinarith only [hdReal]⟩
  have hL : 1 ≤ L := le_max_left _ _
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hLE : 1 ≤ L * E := by
    exact (show (1 : ℝ) = 1 * 1 by ring).trans_le (mul_le_mul hL hE zero_le_one (zero_le_one.trans hL))
  have hFirst : Real.sqrt (d : ℝ) ≤ (d : ℝ) * L * E := by
    have hh := mul_le_mul_of_nonneg_left hLE hdNonneg
    nlinarith only [hRoot, hh]
  have hInvProduct : (endpointEvaluationCoercivity d * r)⁻¹ ≤ E * L := by
    rw [mul_inv]
    exact mul_le_mul hInvS (le_max_right 1 r⁻¹) (inv_nonneg.mpr hr.le) (Real.exp_pos _).le
  have hTerms : Real.sqrt (d : ℝ) + (d : ℝ) * ε / (endpointEvaluationCoercivity d * r) ≤
      (d : ℝ) * L * E * (1 + ε) := by
    have hh := mul_le_mul_of_nonneg_left hInvProduct (mul_nonneg hdNonneg hε)
    rw [← div_eq_mul_inv] at hh
    nlinarith only [hFirst, hh]
  have hInner : Real.sqrt (d : ℝ) * (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) =
      Real.sqrt (d : ℝ) + (d : ℝ) * ε / (endpointEvaluationCoercivity d * r) := by
    calc
      _ = Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) ^ 2 * ε / (endpointEvaluationCoercivity d * r) := by ring
      _ = _ := by rw [Real.sq_sqrt hdNonneg]
  calc
    _ = K * (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) * (1 / Real.sqrt ((b : ℝ) * p)) := by
      dsimp only [K, b]
      ring
    _ ≤ K * (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) *
        ((2 * Real.sqrt (d : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt p)) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = (2 * K / Real.sqrt p) * (Real.sqrt (d : ℝ) + (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) /
        Real.sqrt (m : ℝ) := by
      rw [show K * (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r)) *
        ((2 * Real.sqrt (d : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt p)) =
          (2 * K / Real.sqrt p) *
            (Real.sqrt (d : ℝ) * (1 + Real.sqrt (d : ℝ) * ε / (endpointEvaluationCoercivity d * r))) /
              Real.sqrt (m : ℝ) by ring, hInner]
    _ ≤ (2 * K / Real.sqrt p) * ((d : ℝ) * L * E * (1 + ε)) / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTerms (by positivity)) hmRoot.le
    _ = _ := by dsimp only [K, L, E]; ring

theorem endpoint_small_box_bound_simplified {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {d m : ℕ} (hd : 2 ≤ d) (hm : 4 * d ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    endpointEvaluationSmallBoxBound r p d m ε ≤ Real.exp (1 / 2) *
      ((40 / (1 - Real.exp (-(1 / 4 : ℝ))) * max 1 r⁻¹ / Real.sqrt p) *
        (d : ℝ) * Real.exp (205 * (d : ℝ) ^ 3) * ((1 + ε) / Real.sqrt (m : ℝ))) ^ d := by
  unfold endpointEvaluationSmallBoxBound
  have hGap : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hs : 0 < endpointEvaluationCoercivity d := endpointEvaluationCoercivity_pos (zero_lt_two.trans_le hd)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (endpoint_small_box_base_bound hr hp hd hm hε) d)
    (Real.exp_pos _).le

end KacSecondMomentLimitSet
