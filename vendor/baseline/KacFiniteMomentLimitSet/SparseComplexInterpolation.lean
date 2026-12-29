import KacFiniteMomentLimitSet.ComplexExponentialInterpolation
import KacFiniteMomentLimitSet.ComplexLogCoordinateBounds
import KacFiniteMomentLimitSet.SparseTanhProfile

set_option autoImplicit false

open Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def sparseComplexTanhProfile {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹ * ∑ l, (c l : ℂ) * Complex.tanh z ^ n l

theorem sparseComplexTanhProfile_ofReal {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (u : ℝ) :
    sparseComplexTanhProfile c n (u : ℂ) = (sparseTanhProfile c n u : ℂ) := by
  simp only [sparseComplexTanhProfile, sparseTanhProfile, sparsePolynomial_eval, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_cosh, Complex.ofReal_tanh]

theorem sparseComplexTanhProfile_eq_exponential {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {z : ℂ} (hz : Complex.tanh z ≠ 0) :
    sparseComplexTanhProfile c n z = (Complex.cosh z)⁻¹ *
      complexExponentialSum (fun l => (c l : ℂ)) (fun l => (n l : ℝ)) (sparseComplexLogCoordinate z) := by
  unfold sparseComplexTanhProfile complexExponentialSum sparseComplexLogCoordinate
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [Complex.ofReal_natCast]
  rw [show -(n l : ℂ) * -Complex.log (Complex.tanh z) = (n l : ℂ) * Complex.log (Complex.tanh z) by ring,
    Complex.exp_nat_mul, Complex.exp_log hz]

theorem sparseLogCoordinate_shift_two {u : ℝ} (hu : 1 ≤ u) :
    sparseLogCoordinate (u + 2) ≤ (4 / 5 : ℝ) * sparseLogCoordinate u := by
  have hUpper := (sparseLogCoordinate_scale_bounds (by linarith only [hu] : 1 ≤ u + 2)).2.1
  have hLower := (sparseLogCoordinate_scale_bounds hu).1
  have hExp4 : 5 ≤ Real.exp (4 : ℝ) := by linarith only [Real.add_one_le_exp (4 : ℝ)]
  have hInv : Real.exp (-4 : ℝ) ≤ 1 / 5 := by
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hExp4
  have hScale := mul_le_mul_of_nonneg_right hInv (Real.exp_pos (-2 * u)).le
  have hExp : Real.exp (-2 * (u + 2)) = Real.exp (-4 : ℝ) * Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hExp] at hUpper
  linarith only [hUpper, hLower, hScale]

theorem sparseLogCoordinate_sample_preimage {u s : ℝ} (hu : 1 ≤ u)
    (hs : s ∈ Icc ((4 / 5 : ℝ) * sparseLogCoordinate u) (sparseLogCoordinate u)) :
    ∃ v ∈ Icc u (u + 2), sparseLogCoordinate v = s := by
  exact intermediate_value_Icc' (by linarith : u ≤ u + 2)
    (sparseLogCoordinate_continuousOn (zero_lt_one.trans_le hu)) ⟨(sparseLogCoordinate_shift_two hu).trans hs.1, hs.2⟩

noncomputable def sparseComplexInterpolationConstant (k : ℕ) : ℝ :=
  2 * Real.exp 3 * powerInterpolationConstant k

theorem sparseComplexInterpolationConstant_nonneg (k : ℕ) : 0 ≤ sparseComplexInterpolationConstant k := by
  have h := powerInterpolationConstant_nonneg k
  unfold sparseComplexInterpolationConstant
  positivity

set_option maxHeartbeats 1400000 in
theorem sparse_complex_one_sided_interpolation {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {u M : ℝ} (hu : 2 ≤ u) (hM : 0 ≤ M)
    (hReal : ∀ v ∈ Icc u (u + 2), |sparseTanhProfile c n v| ≤ M)
    {z : ℂ} (hz : ‖z - (u : ℂ)‖ ≤ 1 / 1000) :
    ‖sparseComplexTanhProfile c n z‖ ≤ sparseComplexInterpolationConstant k * M := by
  have hu₁ : 1 ≤ u := by linarith only [hu]
  have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
  let x := sparseLogCoordinate u
  have hx : 0 < x := sparseLogCoordinate_pos hu₀
  have hBall : z ∈ Metric.closedBall (u : ℂ) (1 / 1000 : ℝ) := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hGeometry := complex_log_coordinate_neighborhood_geometry hu hBall
  have hTanh : Complex.tanh z ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt (by linarith only [(complex_tanh_right_strip_lower hGeometry.1 hGeometry.2.1).1] : 0 < ‖Complex.tanh z‖))
  have hSamples (j : Fin k) :
      ‖complexExponentialSum (fun l => (c l : ℂ)) (fun l => (n l : ℝ))
        ((4 * x / 5 + (j.val : ℝ) * (x / (20 * (k : ℝ))) : ℝ) : ℂ)‖ ≤ Real.exp (u + 2) * M := by
    have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
    have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hStep : (j.val : ℝ) * (x / (20 * (k : ℝ))) ≤ x / 20 := by
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) (by positivity : 0 ≤ x / (20 * (k : ℝ)))
      have hEq : (k : ℝ) * (x / (20 * (k : ℝ))) = x / 20 := by field_simp
      rwa [hEq] at h
    have hSample : 4 * x / 5 + (j.val : ℝ) * (x / (20 * (k : ℝ))) ∈ Icc ((4 / 5 : ℝ) * x) x := by
      have hNonneg : 0 ≤ (j.val : ℝ) * (x / (20 * (k : ℝ))) := by positivity
      constructor <;> linarith only [hStep, hNonneg, hx]
    obtain ⟨v, hv, hV⟩ := sparseLogCoordinate_sample_preimage hu₁ hSample
    have hv₀ : 0 < v := hu₀.trans_le hv.1
    have hTanhV : Complex.tanh (v : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_tanh]
      exact_mod_cast (tanh_positive_of_positive hv₀).ne'
    have hCoshV : Complex.cosh (v : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh]
      exact_mod_cast (Real.cosh_pos v).ne'
    have hEq := sparseComplexTanhProfile_eq_exponential c n hTanhV
    rw [sparseComplexTanhProfile_ofReal, sparseComplexLogCoordinate_ofReal hv₀, hV] at hEq
    have hL : complexExponentialSum (fun l => (c l : ℂ)) (fun l => (n l : ℝ))
        ((4 * x / 5 + (j.val : ℝ) * (x / (20 * (k : ℝ))) : ℝ) : ℂ) =
        (Complex.cosh (v : ℂ)) * (sparseTanhProfile c n v : ℂ) := by
      rw [hEq, mul_inv_cancel_left₀ hCoshV]
    rw [hL, norm_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos v),
      Complex.norm_real, Real.norm_eq_abs]
    have hCosh : Real.cosh v ≤ Real.exp (u + 2) := by
      have hExp := Real.exp_le_exp.mpr (show -v ≤ v by linarith only [hv₀])
      rw [Real.cosh_eq]
      exact (by linarith only [hExp] : (Real.exp v + Real.exp (-v)) / 2 ≤ Real.exp v).trans (Real.exp_le_exp.mpr hv.2)
    exact mul_le_mul hCosh (hReal v hv) (abs_nonneg _) (Real.exp_pos _).le
  have hLBound := complex_exponential_one_sided_interpolation (fun l => (c l : ℂ)) (fun l => (n l : ℝ))
    (fun l => Nat.cast_nonneg _) hx (mul_nonneg (Real.exp_pos _).le hM)
    (sparseComplexLogCoordinate_relative_bound hu hz) hSamples
  have hSech : ‖(Complex.cosh z)⁻¹‖ ≤ 2 * Real.exp 1 * Real.exp (-u) := by
    apply (complex_sech_strip_bound (zero_le_one.trans hGeometry.1) hGeometry.2.1).trans
    have hExp : Real.exp (-z.re) ≤ Real.exp 1 * Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hGeometry.2.2])
    linarith only [hExp]
  rw [sparseComplexTanhProfile_eq_exponential c n hTanh, norm_mul]
  apply (mul_le_mul hSech hLBound (norm_nonneg _) (by positivity)).trans_eq
  have hExp : Real.exp 1 * Real.exp (-u) * Real.exp (u + 2) = Real.exp 3 := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold sparseComplexInterpolationConstant
  calc
    _ = 2 * (Real.exp 1 * Real.exp (-u) * Real.exp (u + 2)) * powerInterpolationConstant k * M := by ring
    _ = _ := by rw [hExp]

end KacFiniteMomentLimitSet
