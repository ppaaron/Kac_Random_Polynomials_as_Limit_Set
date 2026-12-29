import Mathlib

/-! Finite paired-sum Abel identities for Section 4.1 of 2611.16157v1.
No recurrence or probability theorem is assumed or asserted in this module. -/

open Finset
open scoped BigOperators

namespace KacLimitSet2611

def prefixSum (a : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), a j

theorem prefixSum_succ (a : ℕ → ℝ) (k : ℕ) :
    prefixSum a (k + 1) = prefixSum a k + a (k + 1) := by
  exact sum_range_succ _ _

/-- Abel summation including the terminal term and the single-term case. -/
theorem finite_abel_identity (a : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (∑ j ∈ range (m + 1), a j * t ^ j) =
      (1 - t) * (∑ k ∈ range m, prefixSum a k * t ^ k) + prefixSum a m * t ^ m := by
  induction m with
  | zero => simp [prefixSum]
  | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ, prefixSum_succ, pow_succ]
      ring

def pairedEval (a b : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), (a j + y * b j) * y ^ (2 * j)

/-- Formula (4.2) for arbitrary paired coefficients in their evaluation order. -/
theorem paired_abel_identity (a b : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    pairedEval a b m y =
      (1 - y ^ 2) * (∑ k ∈ range m, (prefixSum a k + y * prefixSum b k) * y ^ (2 * k))
      + (prefixSum a m + y * prefixSum b m) * y ^ (2 * m) := by
  have hlin (k : ℕ) : prefixSum (fun j => a j + y * b j) k =
      prefixSum a k + y * prefixSum b k := by
    simp [prefixSum, sum_add_distrib, mul_sum]
  simpa only [pairedEval, hlin, pow_mul] using
    finite_abel_identity (fun j => a j + y * b j) m (y ^ 2)

theorem pair_bracket_nonpos {U V y : ℝ} (hUV : U ≤ -|V|) (hy : |y| ≤ 1) :
    U + y * V ≤ 0 := by
  have hmul : y * V ≤ |y| * |V| := by simpa [abs_mul] using le_abs_self (y * V)
  have hbound : |y| * |V| ≤ |V| := by nlinarith [abs_nonneg V]
  linarith

theorem pair_bracket_neg {U V y : ℝ} (hUV : U ≤ -|V|) (hy : |y| < 1)
    (hne : U ≠ 0 ∨ V ≠ 0) : U + y * V < 0 := by
  by_cases hV : V = 0
  · simp only [hV, abs_zero, neg_zero] at hUV
    have hU : U ≠ 0 := hne.resolve_right (not_not.mpr hV)
    simpa [hV] using lt_of_le_of_ne hUV hU
  · have hmul : y * V ≤ |y| * |V| := by simpa [abs_mul] using le_abs_self (y * V)
    have hpos : 0 < |V| := abs_pos.mpr hV
    have hbound : |y| * |V| < |V| := by nlinarith
    linarith

/-- A nonzero coefficient forces a nonzero partial sum. -/
theorem exists_prefixSum_ne_zero {a : ℕ → ℝ} {m : ℕ}
    (hne : ∃ j ≤ m, a j ≠ 0) : ∃ k ≤ m, prefixSum a k ≠ 0 := by
  by_contra! h
  obtain ⟨j, hj, haj⟩ := hne
  cases j with
  | zero => exact haj (by simpa [prefixSum] using h 0 hj)
  | succ j =>
      have h0 := h j (by omega)
      have h1 := h (j + 1) hj
      have hid := prefixSum_succ a j
      rw [h0, h1] at hid
      exact haj (by linarith)

/-- The paired-sum inequalities force strict negativity on the punctured unit interval.
The polynomial need not have a nonzero leading coefficient. -/
theorem pairedEval_neg {a b : ℕ → ℝ} {m : ℕ}
    (hcone : ∀ k ≤ m, prefixSum a k ≤ -|prefixSum b k|)
    (hne : ∃ j ≤ m, a j ≠ 0 ∨ b j ≠ 0)
    {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < 1) : pairedEval a b m y < 0 := by
  have hw (k : ℕ) : 0 < y ^ (2 * k) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hy0) k
  have hfac : 0 < 1 - y ^ 2 := by
    have hab := abs_lt.mp hy
    nlinarith [mul_pos (by linarith : 0 < 1 - y) (by linarith : 0 < 1 + y)]
  have hterm (k : ℕ) (hk : k ≤ m) :
      (prefixSum a k + y * prefixSum b k) * y ^ (2 * k) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (pair_bracket_nonpos (hcone k hk) hy.le) (hw k).le
  have hsum : (∑ k ∈ range m, (prefixSum a k + y * prefixSum b k) * y ^ (2 * k)) ≤ 0 :=
    sum_nonpos (fun k hk => hterm k (by have := mem_range.mp hk; omega))
  have hex : ∃ k ≤ m, prefixSum a k ≠ 0 ∨ prefixSum b k ≠ 0 := by
    obtain ⟨j, hj, haj | hbj⟩ := hne
    · obtain ⟨k, hk, hka⟩ := exists_prefixSum_ne_zero ⟨j, hj, haj⟩
      exact ⟨k, hk, Or.inl hka⟩
    · obtain ⟨k, hk, hkb⟩ := exists_prefixSum_ne_zero ⟨j, hj, hbj⟩
      exact ⟨k, hk, Or.inr hkb⟩
  obtain ⟨k, hk, hkn⟩ := hex
  have hneg : (prefixSum a k + y * prefixSum b k) * y ^ (2 * k) < 0 :=
    mul_neg_of_neg_of_pos (pair_bracket_neg (hcone k hk) hy hkn) (hw k)
  rw [paired_abel_identity]
  by_cases hkm : k = m
  · subst k
    have hs := mul_nonpos_of_nonneg_of_nonpos hfac.le hsum
    linarith
  · have hsneg : (∑ k ∈ range m, (prefixSum a k + y * prefixSum b k) * y ^ (2 * k)) < 0 :=
      sum_neg' (fun j hj => hterm j (by have := mem_range.mp hj; omega))
        ⟨k, mem_range.mpr (by omega), hneg⟩
    have hs := mul_neg_of_pos_of_neg hfac hsneg
    have hm := hterm m le_rfl
    linarith

end KacLimitSet2611
