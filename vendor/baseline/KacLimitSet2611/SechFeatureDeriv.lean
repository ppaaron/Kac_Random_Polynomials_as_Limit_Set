import KacLimitSet2611.SechFeature

/-! Exact derivatives of the real sech features and a local geometric majorant. -/

open Set

namespace KacLimitSet2611

theorem hasDerivAt_sech_reciprocal (u : ℝ) :
    HasDerivAt (fun v : ℝ => (Real.cosh v)⁻¹) (-Real.tanh u * (Real.cosh u)⁻¹) u := by
  convert (Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne' using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem hasDerivAt_tanh_reciprocal (u : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  rw [show Real.tanh = (fun v => Real.sinh v / Real.cosh v) from
    funext Real.tanh_eq_sinh_div_cosh]
  convert h using 1
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]
  rw [inv_pow, one_div]

noncomputable def sechFeatureDeriv (n : ℕ) (u : ℝ) : ℝ :=
  -Real.tanh u * sechFeature n u +
    ((Real.cosh u)⁻¹ ^ 3) * ((n : ℝ) * Real.tanh u ^ (n - 1))

theorem hasDerivAt_sechFeature (n : ℕ) (u : ℝ) :
    HasDerivAt (sechFeature n) (sechFeatureDeriv n u) u := by
  have h := (hasDerivAt_sech_reciprocal u).mul ((hasDerivAt_tanh_reciprocal u).pow n)
  unfold sechFeatureDeriv sechFeature
  convert h using 1
  simp only [Pi.pow_apply]
  ring

theorem norm_sechFeature_le_pow {u r : ℝ} (h : |Real.tanh u| ≤ r) (n : ℕ) :
    ‖sechFeature n u‖ ≤ r ^ n := by
  have hc : 0 < (Real.cosh u)⁻¹ := inv_pos.mpr (Real.cosh_pos u)
  have hc1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  rw [Real.norm_eq_abs, sechFeature, abs_mul, abs_of_pos hc, abs_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) hc1).trans
    (pow_le_pow_left₀ (abs_nonneg _) h n)

theorem norm_sechFeatureDeriv_le {u r : ℝ} (h : |Real.tanh u| ≤ r) (n : ℕ) :
    ‖sechFeatureDeriv n u‖ ≤ r ^ n + (n : ℝ) * r ^ (n - 1) := by
  have hc : 0 < (Real.cosh u)⁻¹ := inv_pos.mpr (Real.cosh_pos u)
  have hc1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  have hleft : ‖-Real.tanh u * sechFeature n u‖ ≤ r ^ n := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs (Real.tanh u)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_tanh_lt_one u).le).trans
      (norm_sechFeature_le_pow h n)
  have hright : ‖((Real.cosh u)⁻¹ ^ 3) * ((n : ℝ) * Real.tanh u ^ (n - 1))‖ ≤
      (n : ℝ) * r ^ (n - 1) := by
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hc,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.le hc1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (Nat.cast_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

theorem summable_monomial_derivative_norm_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1)) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
    (summable_geometric_of_lt_one hr hr1)
  apply (summable_nat_add_iff 1).mp
  simpa [add_mul, one_mul] using h

theorem summable_norm_sechFeatureDeriv (u : ℝ) :
    Summable (fun n => ‖sechFeatureDeriv n u‖) := by
  let r := |Real.tanh u|
  have hs := (summable_geometric_of_lt_one (abs_nonneg _) (Real.abs_tanh_lt_one u)).add
    (summable_monomial_derivative_norm_bound (r := r) (abs_nonneg _) (Real.abs_tanh_lt_one u))
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_sechFeatureDeriv_le (u := u) (r := r) le_rfl)

end KacLimitSet2611
