import KacFiniteMomentLimitSet.ComplexSectionDerivative
import KacFiniteMomentLimitSet.SparseLogCoordinate

set_option autoImplicit false

open Metric Set

namespace KacFiniteMomentLimitSet

noncomputable def sparseComplexLogCoordinate (z : ℂ) : ℂ := -Complex.log (Complex.tanh z)

theorem sparseComplexLogCoordinate_ofReal {u : ℝ} (hu : 0 < u) :
    sparseComplexLogCoordinate (u : ℂ) = (sparseLogCoordinate u : ℂ) := by
  unfold sparseComplexLogCoordinate sparseLogCoordinate
  rw [← Complex.ofReal_tanh, ← Complex.ofReal_log (tanh_positive_of_positive hu).le, Complex.ofReal_neg]

theorem complex_tanh_right_strip_lower {z : ℂ} (hx : 1 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ ‖Complex.tanh z‖ ∧ (1 / 2 : ℝ) ≤ (Complex.tanh z).re := by
  have hSmall : ‖1 - Complex.tanh z‖ ≤ 1 / 2 := by
    have h := (complex_tanh_strip_bounds (zero_le_one.trans hx) hy).2
    linarith only [h, exp_neg_two_le_quarter hx]
  have hTriangle : (1 : ℝ) ≤ ‖1 - Complex.tanh z‖ + ‖Complex.tanh z‖ := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (1 - Complex.tanh z) (Complex.tanh z)
  have hRe := (Complex.abs_re_le_norm (1 - Complex.tanh z)).trans hSmall
  simp only [Complex.sub_re, Complex.one_re] at hRe
  exact ⟨by linarith only [hTriangle, hSmall], by linarith only [(abs_le.mp hRe).2]⟩

theorem sparseComplexLogCoordinate_hasDerivAt {z : ℂ} (hx : 1 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    HasDerivAt sparseComplexLogCoordinate
      (-((Complex.tanh z)⁻¹ * (Complex.cosh z)⁻¹ ^ 2)) z := by
  have hSlit : Complex.tanh z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (by linarith only [(complex_tanh_right_strip_lower hx hy).2]))
  exact ((Complex.hasDerivAt_log hSlit).comp z
    (complex_tanh_hasDerivAt (complex_cosh_strip_ne_zero (zero_le_one.trans hx) hy))).neg

theorem sparseComplexLogCoordinate_derivative_bound {z : ℂ} (hx : 1 ≤ z.re) (hy : |z.im| ≤ 1 / 4) :
    ‖-((Complex.tanh z)⁻¹ * (Complex.cosh z)⁻¹ ^ 2)‖ ≤ 8 * Real.exp (-2 * z.re) := by
  have hT := (complex_tanh_right_strip_lower hx hy).1
  have hT₀ : 0 < ‖Complex.tanh z‖ := by linarith only [hT]
  have hInv : ‖(Complex.tanh z)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_iff₀ hT₀).mpr (by linarith only [hT])
  have hSech := complex_sech_strip_bound (zero_le_one.trans hx) hy
  rw [norm_neg, norm_mul, norm_pow]
  calc
    _ ≤ 2 * (2 * Real.exp (-z.re)) ^ 2 :=
      mul_le_mul hInv (pow_le_pow_left₀ (norm_nonneg _) hSech 2) (sq_nonneg _) (by norm_num)
    _ = _ := by
      have hExp : Real.exp (-z.re) ^ 2 = Real.exp (-2 * z.re) := by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, hExp]
      ring

theorem complex_log_coordinate_neighborhood_geometry {u : ℝ} (hu : 2 ≤ u) {w : ℂ}
    (hw : w ∈ closedBall (u : ℂ) (1 / 1000 : ℝ)) :
    1 ≤ w.re ∧ |w.im| ≤ 1 / 4 ∧ u - 1 / 1000 ≤ w.re := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hRe := (Complex.abs_re_le_norm (w - (u : ℂ))).trans hw
  have hIm := (Complex.abs_im_le_norm (w - (u : ℂ))).trans hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hRe hIm
  have hRe₀ := (abs_le.mp hRe).1
  exact ⟨by linarith only [hu, hRe₀], by linarith only [hIm], by linarith only [hRe₀]⟩

theorem sparseComplexLogCoordinate_local_lipschitz {u : ℝ} (hu : 2 ≤ u) {z : ℂ}
    (hz : z ∈ closedBall (u : ℂ) (1 / 1000 : ℝ)) :
    ‖sparseComplexLogCoordinate z - sparseComplexLogCoordinate (u : ℂ)‖ ≤
      (32 * Real.exp (-2 * u)) * ‖z - (u : ℂ)‖ := by
  have hD (w : ℂ) (hw : w ∈ closedBall (u : ℂ) (1 / 1000 : ℝ)) :=
    sparseComplexLogCoordinate_hasDerivAt (complex_log_coordinate_neighborhood_geometry hu hw).1
      (complex_log_coordinate_neighborhood_geometry hu hw).2.1
  have hBound (w : ℂ) (hw : w ∈ closedBall (u : ℂ) (1 / 1000 : ℝ)) :
      ‖-((Complex.tanh w)⁻¹ * (Complex.cosh w)⁻¹ ^ 2)‖ ≤ 32 * Real.exp (-2 * u) := by
    have hGeometry := complex_log_coordinate_neighborhood_geometry hu hw
    have hExp : Real.exp (-2 * w.re) ≤ Real.exp (2 * (1 / 1000 : ℝ)) * Real.exp (-2 * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hGeometry.2.2]
    have hConst : Real.exp (2 * (1 / 1000 : ℝ)) ≤ 4 :=
      (Real.exp_le_exp.mpr (by norm_num : 2 * (1 / 1000 : ℝ) ≤ 1)).trans (by linarith only [Real.exp_one_lt_three])
    have hSaving := hExp.trans (mul_le_mul_of_nonneg_right hConst (Real.exp_pos (-2 * u)).le)
    exact (sparseComplexLogCoordinate_derivative_bound hGeometry.1 hGeometry.2.1).trans (by linarith only [hSaving])
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hD w hw).hasDerivWithinAt) hBound (convex_closedBall (u : ℂ) (1 / 1000 : ℝ))
    (mem_closedBall_self (by norm_num)) hz

theorem sparseComplexLogCoordinate_relative_bound {u : ℝ} (hu : 2 ≤ u) {z : ℂ}
    (hz : ‖z - (u : ℂ)‖ ≤ 1 / 1000) :
    ‖sparseComplexLogCoordinate z - (sparseLogCoordinate u : ℂ)‖ ≤ sparseLogCoordinate u / 20 := by
  have hBall : z ∈ closedBall (u : ℂ) (1 / 1000 : ℝ) := by rwa [mem_closedBall, dist_eq_norm]
  have h := sparseComplexLogCoordinate_local_lipschitz hu hBall
  rw [sparseComplexLogCoordinate_ofReal (by linarith only [hu] : 0 < u)] at h
  have hProduct := mul_le_mul_of_nonneg_left hz (show 0 ≤ 32 * Real.exp (-2 * u) by positivity)
  have hScale := (sparseLogCoordinate_scale_bounds (by linarith only [hu] : 1 ≤ u)).1
  linarith only [h, hProduct, hScale, Real.exp_pos (-2 * u)]

end KacFiniteMomentLimitSet
