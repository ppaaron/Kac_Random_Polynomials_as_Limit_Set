import KacFiniteMomentLimitSet.GeometricRows

set_option autoImplicit false

open Finset

namespace KacFiniteMomentLimitSet

theorem indexGap_cast_abs (i j : ℕ) :
    ((indexGap i j : ℕ) : ℝ) = |(i : ℝ) - (j : ℝ)| := by
  rcases le_total i j with hij | hji
  · have hCast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    simp only [indexGap, max_eq_right hij, min_eq_left hij, Nat.cast_sub hij,
      abs_of_nonpos (sub_nonpos.mpr hCast)]
    ring
  · have hCast : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
    simp only [indexGap, max_eq_left hji, min_eq_right hji, Nat.cast_sub hji,
      abs_of_nonneg (sub_nonneg.mpr hCast)]

theorem exponential_sampling_kernel_geometric (i j : ℕ) (b : ℝ) :
    Real.exp (-b * |(i : ℝ) - (j : ℝ)|) = Real.exp (-b) ^ indexGap i j := by
  rw [← indexGap_cast_abs, ← Real.exp_nat_mul]
  congr 1
  ring

theorem exponential_geometric_tail_bound {b : ℝ} (hb : 0 < b) :
    Real.exp (-b) / (1 - Real.exp (-b)) ≤ b⁻¹ := by
  have hr : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hb])
  have hDen : 0 < 1 - Real.exp (-b) := by linarith only [hr]
  have hProd : Real.exp (-b) * (b + 1) ≤ 1 := by
    calc
      _ ≤ Real.exp (-b) * Real.exp b :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) (Real.exp_pos (-b)).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [inv_eq_one_div, div_le_div_iff₀ hDen hb]
  nlinarith only [hProd]

theorem exponential_sampling_row_budget {N : ℕ} (i : Fin N) {b : ℝ} (hb : 0 < b) :
    (∑ j : Fin N, Real.exp (-b * |(i.val : ℝ) - (j.val : ℝ)|)) ≤ 1 + 2 / b := by
  simp_rw [exponential_sampling_kernel_geometric]
  have hr : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hb])
  have hOff := geometric_off_diagonal_row_sum i (Real.exp_pos (-b)).le hr
  have hTail := exponential_geometric_tail_bound hb
  have hSplit :
      (∑ j : Fin N, Real.exp (-b) ^ indexGap i.val j.val) =
      (∑ j ∈ univ.erase i, Real.exp (-b) ^ indexGap i.val j.val) + 1 := by
    have h := sum_erase_add univ (fun j : Fin N => Real.exp (-b) ^ indexGap i.val j.val) (mem_univ i)
    simpa only [indexGap, max_self, min_self, Nat.sub_self, pow_zero] using h.symm
  rw [hSplit]
  have hOff' : (∑ j ∈ univ.erase i, Real.exp (-b) ^ indexGap i.val j.val) ≤ 2 * b⁻¹ := by
    calc
      _ ≤ 2 * Real.exp (-b) / (1 - Real.exp (-b)) := hOff
      _ = 2 * (Real.exp (-b) / (1 - Real.exp (-b))) := by ring
      _ ≤ 2 * b⁻¹ := mul_le_mul_of_nonneg_left hTail (by norm_num)
  rw [div_eq_mul_inv]
  linarith only [hOff']

end KacFiniteMomentLimitSet
