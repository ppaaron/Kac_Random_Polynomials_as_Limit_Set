import KacLimitSet2611.WienerHopfDensity

/-! A global derivative bound for the scalar Wiener–Hopf density. -/

namespace KacLimitSet2611

theorem hasDerivAt_whDensity (x : ℝ) :
    HasDerivAt whDensity (-whDensity x * Real.tanh x) x := by
  have hx := (Real.cosh_pos x).ne'
  have h := ((Real.hasDerivAt_cosh x).inv hx).const_mul (1/Real.pi)
  convert h using 1
  rw [whDensity, Real.tanh_eq_sinh_div_cosh]
  field_simp [hx]

theorem abs_whDensity_sub_le (x y : ℝ) :
    |whDensity x-whDensity y| ≤ (1/Real.pi)*|x-y| := by
  have hd (t : ℝ) : ‖deriv whDensity t‖ ≤ 1/Real.pi := by
    rw [Real.norm_eq_abs, (hasDerivAt_whDensity t).deriv, abs_mul, abs_neg,
      abs_of_pos (whDensity_pos t)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one t).le (whDensity_pos t).le).trans
      (by rw [mul_one]; exact whDensity_le t)
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hasDerivAt_whDensity t).differentiableAt) (fun t _ => hd t)
    (Set.mem_univ y) (Set.mem_univ x)

end KacLimitSet2611
