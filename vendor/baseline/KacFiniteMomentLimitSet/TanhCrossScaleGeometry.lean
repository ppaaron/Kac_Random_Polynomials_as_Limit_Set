import KacFiniteMomentLimitSet.FilteredDerivativeVariance

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

noncomputable def gaussianCrossScale (u v : ℝ) : ℝ :=
  (1 - Real.tanh u * Real.tanh v)⁻¹

theorem gaussianCrossScale_symm (u v : ℝ) : gaussianCrossScale u v = gaussianCrossScale v u := by
  simp only [gaussianCrossScale, mul_comm]

theorem gaussianTimeScale_bounds {u : ℝ} (hu : 2 ≤ u) :
    2 ≤ Real.cosh u ^ 2 ∧ Real.tanh u ^ 2 = 1 - (Real.cosh u ^ 2)⁻¹ := by
  have hCosh : 3 / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith only [Real.add_one_le_exp u, Real.exp_pos (-u), hu]
  exact ⟨by nlinarith only [hCosh], by simpa only [inv_pow] using (filteredGaussian_moment_scale hu).2.2.2⟩

theorem tanh_cross_bounds {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    1 / 2 ≤ Real.tanh u * Real.tanh v ∧ Real.tanh u * Real.tanh v < 1 := by
  obtain ⟨hy, hτ, hτ₁, hTanh⟩ := filteredGaussian_moment_scale hu
  obtain ⟨hz, hσ, hσ₁, hTanh'⟩ := filteredGaussian_moment_scale hv
  have hy₂ : (1 : ℝ) / 2 ≤ Real.tanh u ^ 2 := by linarith only [hTanh, hτ₁]
  have hz₂ : (1 : ℝ) / 2 ≤ Real.tanh v ^ 2 := by linarith only [hTanh', hσ₁]
  refine ⟨?_, ?_⟩
  · rcases le_total (Real.tanh u) (Real.tanh v) with h | h
    · have hm := mul_le_mul_of_nonneg_left h hy.le
      nlinarith only [hy₂, hm]
    · have hm := mul_le_mul_of_nonneg_right h hz.le
      nlinarith only [hz₂, hm]
  · exact (mul_le_of_le_one_right hy.le (Real.tanh_lt_one v).le).trans_lt (Real.tanh_lt_one u)

theorem gaussianCrossScale_ge_two {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) : 2 ≤ gaussianCrossScale u v := by
  obtain ⟨hLower, hUpper⟩ := tanh_cross_bounds hu hv
  rw [gaussianCrossScale, inv_eq_one_div]
  apply (le_div_iff₀ (sub_pos.mpr hUpper)).mpr
  linarith only [hLower]

theorem gaussianCrossScale_le_left {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    gaussianCrossScale u v ≤ 2 * Real.cosh u ^ 2 := by
  have hy := (filteredGaussian_moment_scale hu).1
  have hm := (gaussianTimeScale_bounds hu).2
  have hProduct : Real.tanh u * Real.tanh v ≤ Real.tanh u :=
    mul_le_of_le_one_right hy.le (Real.tanh_lt_one v).le
  have hGap : (Real.cosh u ^ 2)⁻¹ / 2 ≤ 1 - Real.tanh u * Real.tanh v := by
    nlinarith only [hProduct, hm, sq_nonneg (1 - Real.tanh u)]
  have hNative : 0 < Real.cosh u ^ 2 := sq_pos_of_pos (Real.cosh_pos u)
  have hMul := mul_le_mul_of_nonneg_left hGap hNative.le
  have hCancel := mul_inv_cancel₀ hNative.ne'
  rw [gaussianCrossScale, inv_eq_one_div]
  apply (div_le_iff₀ (sub_pos.mpr (tanh_cross_bounds hu hv).2)).mpr
  nlinarith only [hMul, hCancel]

theorem gaussianCrossScale_le_right {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    gaussianCrossScale u v ≤ 2 * Real.cosh v ^ 2 := by
  rw [gaussianCrossScale_symm]
  exact gaussianCrossScale_le_left hv hu

theorem gaussianCrossScale_reconstruct {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    1 - (gaussianCrossScale u v)⁻¹ = Real.tanh u * Real.tanh v := by
  rw [gaussianCrossScale, inv_inv]
  ring

theorem cosh_ratio_exp_decay {u v : ℝ} (hu : 0 ≤ u) (_huv : u ≤ v) :
    Real.cosh u / Real.cosh v ≤ 2 * Real.exp (-(v - u)) := by
  have hUpper : Real.cosh u ≤ Real.exp u := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (by linarith only [hu] : -u ≤ u)
    linarith only [h]
  have hLower : Real.exp v / 2 ≤ Real.cosh v := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-v)]
  apply (div_le_iff₀ (Real.cosh_pos v)).mpr
  have h := mul_le_mul_of_nonneg_left hLower (Real.exp_pos (-(v - u))).le
  have hCancel : Real.exp (-(v - u)) * Real.exp v = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith only [hUpper, h, hCancel]

end KacFiniteMomentLimitSet
