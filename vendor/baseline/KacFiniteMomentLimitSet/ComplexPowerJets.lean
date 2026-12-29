import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def complexPowerJet (t : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  (∏ l ∈ range j, (t - (l : ℂ))) * (x : ℂ) ^ (t - (j : ℂ))

theorem complexPowerJet_zero (t : ℂ) (x : ℝ) : complexPowerJet t 0 x = (x : ℂ) ^ t := by
  simp only [complexPowerJet, range_zero, prod_empty, Nat.cast_zero, sub_zero, one_mul]

theorem complexPowerJet_hasDerivAt {t : ℂ} {k j : ℕ} (ht : (k : ℝ) ≤ t.re) (hj : j < k)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (complexPowerJet t j) (complexPowerJet t (j + 1) x) x := by
  have hExponent : t - (j : ℂ) ≠ 0 := by
    intro hZero
    have h := congrArg Complex.re hZero
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at h
    have hjCast : (j : ℝ) < k := Nat.cast_lt.mpr hj
    linarith only [h, ht, hjCast]
  have h := (hasDerivAt_ofReal_cpow_const hx.ne' hExponent).const_mul (∏ l ∈ range j, (t - (l : ℂ)))
  have hEq : complexPowerJet t (j + 1) x =
      (∏ l ∈ range j, (t - (l : ℂ))) * ((t - (j : ℂ)) * (x : ℂ) ^ (t - (j : ℂ) - 1)) := by
    unfold complexPowerJet
    rw [prod_range_succ]
    have hArg : t - ((j + 1 : ℕ) : ℂ) = t - (j : ℂ) - 1 := by push_cast; ring
    rw [hArg]
    ring
  rw [hEq]
  exact h

theorem complexPowerJet_norm_bound {t : ℂ} {k j : ℕ} (ht : (k : ℝ) ≤ t.re) (hj : j ≤ k)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    ‖complexPowerJet t j x‖ ≤ (‖t‖ + (k : ℝ) + 1) ^ k := by
  have hBase : 1 ≤ ‖t‖ + (k : ℝ) + 1 := by linarith only [norm_nonneg t, Nat.cast_nonneg (α := ℝ) k]
  have hProduct : ‖∏ l ∈ range j, (t - (l : ℂ))‖ ≤ (‖t‖ + (k : ℝ) + 1) ^ j := by
    rw [norm_prod]
    apply (prod_le_prod (fun _ _ => norm_nonneg _) ?_).trans_eq
      (by rw [prod_const, card_range])
    intro l hl
    have hlCast : (l : ℝ) ≤ k := Nat.cast_le.mpr ((mem_range.mp hl).le.trans hj)
    have hN : ‖(l : ℂ)‖ = (l : ℝ) := by simp
    have h := norm_sub_le t (l : ℂ)
    rw [hN] at h
    linarith only [h, hlCast]
  have hExponent : 0 ≤ (t - (j : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    have hjCast : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
    linarith only [ht, hjCast]
  have hPower : ‖(x : ℂ) ^ (t - (j : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    exact Real.rpow_le_one hx.le hx₁ hExponent
  rw [complexPowerJet, norm_mul]
  calc
    _ ≤ (‖t‖ + (k : ℝ) + 1) ^ j * 1 := mul_le_mul hProduct hPower (norm_nonneg _) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ hBase hj

theorem complexPowerJet_re_hasDerivAt {t : ℂ} {k j : ℕ} (ht : (k : ℝ) ≤ t.re) (hj : j < k)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => (complexPowerJet t j u).re) (complexPowerJet t (j + 1) x).re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (complexPowerJet_hasDerivAt ht hj hx)

theorem complexPowerJet_im_hasDerivAt {t : ℂ} {k j : ℕ} (ht : (k : ℝ) ≤ t.re) (hj : j < k)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => (complexPowerJet t j u).im) (complexPowerJet t (j + 1) x).im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (complexPowerJet_hasDerivAt ht hj hx)

end KacFiniteMomentLimitSet
