import Mathlib

/-! Deterministic estimates for detecting a double zero by values on a finite grid. -/

open Set Filter
open scoped Topology

namespace KacLimitSet2611

theorem norm_sub_le_of_mem_uIcc_right {x y z : ℝ} (hz : z ∈ uIcc x y) :
    ‖z - x‖ ≤ ‖y - x‖ := by
  simpa only [dist_comm x, Real.dist_eq, Real.norm_eq_abs] using Real.dist_left_le_of_mem_uIcc hz

theorem norm_le_sq_of_double_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {a b x y M : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hM : 0 ≤ M) (hb : ∀ t ∈ Icc a b, ‖deriv (deriv f) t‖ ≤ M)
    (hzero : f x = 0) (hderiv : deriv f x = 0) : ‖f y‖ ≤ M * ‖y - x‖ ^ 2 := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hbound (z : ℝ) (hz : z ∈ uIcc x y) : ‖deriv f z‖ ≤ M * ‖y - x‖ := by
    have hz' := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hd.differentiable (by norm_num) t) hb (convex_Icc a b) hx (hsub hz)
    rw [hderiv, sub_zero] at hz'
    exact hz'.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_uIcc_right hz) hM)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hf.differentiable (by norm_num) t) hbound (convex_uIcc x y)
    left_mem_uIcc right_mem_uIcc
  simpa only [hzero, sub_zero, pow_two, mul_assoc] using hh

noncomputable def unitGridPoint (a : ℝ) (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  a + (j.val : ℝ) / ((n : ℝ) + 1)

theorem unitGridPoint_mem (a : ℝ) (n : ℕ) (j : Fin (n + 2)) :
    unitGridPoint a n j ∈ Icc a (a + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hj : j.val ≤ n + 1 := Nat.le_of_lt_succ j.isLt
  have hj' : (j.val : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
  have hdiv : (j.val : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hpos).2 hj'
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl hdiv⟩

theorem exists_unitGridPoint_near (a : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    ∃ j : Fin (n + 2), ‖unitGridPoint a n j - x‖ ≤ 1 / ((n : ℝ) + 1) := by
  let d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let v : ℝ := (x - a) * d
  have hv0 : 0 ≤ v := mul_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hv1 : v ≤ d := by
    dsimp [v]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show x - a ≤ 1 by linarith [hx.2]) hd.le
  have hfloor := Nat.floor_le hv0
  have hlt := Nat.lt_floor_add_one v
  have hj : ⌊v⌋₊ < n + 2 := by
    have h : (⌊v⌋₊ : ℝ) ≤ (n : ℝ) + 1 := hfloor.trans hv1
    have h' : ⌊v⌋₊ ≤ n + 1 := by exact_mod_cast h
    exact Nat.lt_succ_of_le h'
  refine ⟨⟨⌊v⌋₊, hj⟩, ?_⟩
  change ‖a + (⌊v⌋₊ : ℝ) / d - x‖ ≤ 1 / d
  have hleft : (⌊v⌋₊ : ℝ) / d ≤ x - a := (div_le_iff₀ hd).2 hfloor
  have hright : x - a ≤ (⌊v⌋₊ : ℝ) / d + 1 / d := by
    rw [← add_div]
    exact (le_div_iff₀ hd).2 hlt.le
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : a + (⌊v⌋₊ : ℝ) / d - x ≤ 0)]
  linarith

end KacLimitSet2611
