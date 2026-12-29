import KacFiniteMomentLimitSet.TanhCrossScaleGeometry
import KacFiniteMomentLimitSet.ComplexKacKernel

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

noncomputable def filteredComplexScaleDilation : ℝ := 16 * Real.exp 1

theorem filteredComplexScaleDilation_ge_one : 1 ≤ filteredComplexScaleDilation := by
  dsimp only [filteredComplexScaleDilation]
  have h : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  linarith only [h]

theorem complex_disk_real_geometry {u : ℝ} (hu : 2 ≤ u) {z : ℂ} (hz : ‖z - (u : ℂ)‖ ≤ 1 / 4) :
    0 ≤ z.re ∧ |z.im| ≤ 1 / 4 ∧ z.re ≤ u + 1 / 2 := by
  have hRe := (Complex.abs_re_le_norm (z - (u : ℂ))).trans hz
  have hIm := (Complex.abs_im_le_norm (z - (u : ℂ))).trans hz
  simp only [Complex.sub_re, Complex.ofReal_re] at hRe
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hIm
  obtain ⟨hR₀, hR₁⟩ := abs_le.mp hRe
  exact ⟨by linarith only [hu, hR₀], hIm, by linarith only [hR₁]⟩

theorem complex_disk_scale_exp_bound {u : ℝ} (hu : 2 ≤ u) {z : ℂ} (hz : ‖z - (u : ℂ)‖ ≤ 1 / 4) :
    4 * Real.exp (2 * z.re) ≤ filteredComplexScaleDilation * Real.cosh u ^ 2 := by
  have hRe := (complex_disk_real_geometry hu hz).2.2
  have hCosh : Real.exp u ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-u)]
  have hCoshSq : Real.exp (2 * u) ≤ 4 * Real.cosh u ^ 2 := by
    have h := pow_le_pow_left₀ (Real.exp_pos u).le hCosh 2
    have he : Real.exp u ^ 2 = Real.exp (2 * u) := by
      rw [← Real.exp_nat_mul]
      congr 1
    rw [he, mul_pow] at h
    norm_num at h
    exact h
  calc
    4 * Real.exp (2 * z.re) ≤ 4 * Real.exp (2 * u + 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hRe])) (by norm_num)
    _ = 4 * Real.exp 1 * Real.exp (2 * u) := by rw [Real.exp_add]; ring
    _ ≤ 4 * Real.exp 1 * (4 * Real.cosh u ^ 2) :=
      mul_le_mul_of_nonneg_left hCoshSq (by positivity)
    _ = _ := by unfold filteredComplexScaleDilation; ring

theorem complex_disk_tanh_square_bound {u : ℝ} (hu : 2 ≤ u) {z : ℂ} (hz : ‖z - (u : ℂ)‖ ≤ 1 / 4) :
    ‖Complex.tanh z‖ ^ 2 ≤ 1 - (filteredComplexScaleDilation * Real.cosh u ^ 2)⁻¹ := by
  obtain ⟨hRe, hIm, _⟩ := complex_disk_real_geometry hu hz
  have hTanh := (complex_tanh_strip_bounds hRe hIm).1
  have hTanh₁ := (complex_tanh_strip_lt_one hRe hIm).le
  have hTanhSq : ‖Complex.tanh z‖ ^ 2 ≤ ‖Complex.tanh z‖ := by
    nlinarith only [norm_nonneg (Complex.tanh z), hTanh₁, sq_nonneg (1 - ‖Complex.tanh z‖)]
  have hExp := complex_disk_scale_exp_bound hu hz
  have hInv := inv_anti₀ (by positivity : 0 < 4 * Real.exp (2 * z.re)) hExp
  have hEq : (4 * Real.exp (2 * z.re))⁻¹ = Real.exp (-2 * z.re) / 4 := by
    rw [show -2 * z.re = -(2 * z.re) by ring, Real.exp_neg]
    ring
  rw [hEq] at hInv
  linarith only [hTanh, hTanhSq, hInv]

end KacFiniteMomentLimitSet
