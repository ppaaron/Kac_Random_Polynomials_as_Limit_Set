import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem inverse_sqrt_succ_le_increment (j : ℕ) :
    (1 : ℝ) / Real.sqrt ((j : ℝ) + 1) ≤ 2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) := by
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (j : ℝ) + 1))).mpr
  have hA := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
  have hB := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
  nlinarith only [hA, hB, sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))]

theorem sum_range_inverse_sqrt_succ_le (R : ℕ) :
    (∑ j ∈ Finset.range R, (1 : ℝ) / Real.sqrt ((j : ℝ) + 1)) ≤ 2 * Real.sqrt (R : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih (inverse_sqrt_succ_le_increment R)).trans_eq (by ring)

theorem log_exp_one_add_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.exp 1 + x) ≤ 1 + 2 * Real.sqrt x := by
  have hExpOne : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hSq : (1 + Real.sqrt x) ^ 2 ≤ Real.exp (2 * Real.sqrt x) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt x)
      (by linarith only [Real.add_one_le_exp (Real.sqrt x)] : 1 + Real.sqrt x ≤ Real.exp (Real.sqrt x)) 2
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using h
  have hSmall : 1 + x ≤ Real.exp (2 * Real.sqrt x) := by
    nlinarith only [hSq, Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have hLog : Real.log (1 + x) ≤ 2 * Real.sqrt x := by
    simpa only [Real.log_exp] using Real.log_le_log (by positivity : (0 : ℝ) < 1 + x) hSmall
  have hBig : Real.exp 1 + x ≤ Real.exp 1 * (1 + x) := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hExpOne)]
  have h := Real.log_le_log (by positivity : (0 : ℝ) < Real.exp 1 + x) hBig
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
  linarith only [h, hLog]

theorem sum_range_shallow_baseline_logs_le {T : ℝ} (hT : 0 ≤ T) (R : ℕ) :
    (∑ j ∈ Finset.range R, Real.log (Real.exp 1 + T / ((j : ℝ) + 1))) ≤
      (R : ℝ) + 4 * Real.sqrt T * Real.sqrt (R : ℝ) := by
  have hTerm (j : ℕ) : Real.log (Real.exp 1 + T / ((j : ℝ) + 1)) ≤
      1 + (2 * Real.sqrt T) * (1 / Real.sqrt ((j : ℝ) + 1)) := by
    refine (log_exp_one_add_le_sqrt (div_nonneg hT (by positivity))).trans_eq ?_
    rw [Real.sqrt_div hT]
    ring
  calc
    _ ≤ ∑ j ∈ Finset.range R, (1 + (2 * Real.sqrt T) * (1 / Real.sqrt ((j : ℝ) + 1))) :=
      Finset.sum_le_sum (fun j _ => hTerm j)
    _ = (R : ℝ) + (2 * Real.sqrt T) * ∑ j ∈ Finset.range R, (1 / Real.sqrt ((j : ℝ) + 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ ≤ (R : ℝ) + (2 * Real.sqrt T) * (2 * Real.sqrt (R : ℝ)) := by
      gcongr
      exact sum_range_inverse_sqrt_succ_le R
    _ = _ := by ring

theorem exists_small_shallow_baseline_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : ℝ) (R : ℕ), 0 ≤ T → (R : ℝ) ≤ δ * T →
      (∑ j ∈ Finset.range R, Real.log (Real.exp 1 + T / ((j : ℝ) + 1))) ≤ ε * T := by
  let k := min 1 (ε / 10)
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have hkOne : k ≤ 1 := min_le_left _ _
  have hkε : k ≤ ε / 10 := min_le_right _ _
  refine ⟨k ^ 2, sq_pos_of_pos hk, ?_⟩
  intro T R hT hR
  have hSqrt : Real.sqrt (R : ℝ) ≤ k * Real.sqrt T := by
    have h := Real.sqrt_le_sqrt hR
    simpa only [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs, abs_of_pos hk] using h
  have hK : k ^ 2 + 4 * k ≤ ε := by
    have hSq := mul_le_mul_of_nonneg_left hkOne hk.le
    nlinarith only [hSq, hkε, hε]
  refine (sum_range_shallow_baseline_logs_le hT R).trans ?_
  have hProd := mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ 4 * Real.sqrt T by positivity)
  have hS : 4 * Real.sqrt T * (k * Real.sqrt T) = 4 * k * T := by
    calc
      _ = 4 * k * (Real.sqrt T) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hT]
  rw [hS] at hProd
  have hTotal := mul_le_mul_of_nonneg_right hK hT
  nlinarith only [hR, hProd, hTotal]

end KacFiniteMomentLimitSet
