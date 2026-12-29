import Mathlib

/-! An exact feature expansion of the stationary sech covariance kernel.
Finite truncations are uniformly bounded and positive quadratic forms;
the expansion is proved for all real arguments and all truncation orders. -/

open Filter Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def sechFeature (n : ℕ) (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹ * Real.tanh x ^ n

noncomputable def sechSection (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ range N, sechFeature n x * sechFeature n y

theorem continuous_sechFeature (n : ℕ) : Continuous (sechFeature n) := by
  have ht : Continuous (Real.tanh) := by
    rw [show Real.tanh = (fun x => Real.sinh x / Real.cosh x) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  exact (Real.continuous_cosh.inv₀ (fun x => (Real.cosh_pos x).ne')).mul (ht.pow n)

theorem abs_tanh_mul_lt_one (x y : ℝ) : |Real.tanh x * Real.tanh y| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one y).le).trans_lt
    (Real.abs_tanh_lt_one x)

theorem sech_geometric_identity (x y : ℝ) :
    ((Real.cosh x)⁻¹*(Real.cosh y)⁻¹) * (1-Real.tanh x*Real.tanh y)⁻¹ =
      (Real.cosh (x-y))⁻¹ := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  have hsub := (Real.cosh_pos (x-y)).ne'
  have ht : 1-Real.tanh x*Real.tanh y ≠ 0 := by
    have hh := lt_of_le_of_lt (le_abs_self _) (abs_tanh_mul_lt_one x y)
    linarith
  have he : (1-Real.tanh x*Real.tanh y)*(Real.cosh x*Real.cosh y) = Real.cosh (x-y) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
    field_simp
  rw [← he]
  field_simp

theorem hasSum_sechFeature (x y : ℝ) :
    HasSum (fun n => sechFeature n x * sechFeature n y) (Real.cosh (x-y))⁻¹ := by
  have hh := (hasSum_geometric_of_abs_lt_one (abs_tanh_mul_lt_one x y)).mul_left
    ((Real.cosh x)⁻¹*(Real.cosh y)⁻¹)
  rw [sech_geometric_identity] at hh
  convert hh using 1
  ext n
  simp only [sechFeature, mul_pow]
  ring

theorem tendsto_sechSection (x y : ℝ) :
    Tendsto (fun N => sechSection N x y) atTop (𝓝 ((Real.cosh (x-y))⁻¹)) :=
  (hasSum_sechFeature x y).tendsto_sum_nat

theorem sechSection_diag_le_one (N : ℕ) (x : ℝ) : sechSection N x x ≤ 1 := by
  have hs := hasSum_sechFeature x x
  have hh := Summable.sum_le_tsum (range N) (fun n _ => mul_self_nonneg (sechFeature n x)) hs.summable
  rw [hs.tsum_eq] at hh
  simpa only [sechSection, sub_self, Real.cosh_zero, inv_one] using hh

theorem sechSection_abs_le_one (N : ℕ) (x y : ℝ) : |sechSection N x y| ≤ 1 := by
  have hx := sechSection_diag_le_one N x
  have hy := sechSection_diag_le_one N y
  have hx0 : 0 ≤ sechSection N x x := sum_nonneg (fun n _ => mul_self_nonneg _)
  have hy0 : 0 ≤ sechSection N y y := sum_nonneg (fun n _ => mul_self_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq (range N) (fun n => sechFeature n x) (fun n => sechFeature n y)
  simp only [pow_two] at hcs
  change sechSection N x y * sechSection N x y ≤ sechSection N x x * sechSection N y y at hcs
  have hm : sechSection N x x * sechSection N y y ≤ 1 := by nlinarith
  exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith)

theorem abs_sechFeature_le_one (n : ℕ) (x : ℝ) : |sechFeature n x| ≤ 1 := by
  unfold sechFeature
  rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos x)), abs_pow]
  calc
    _ ≤ 1*1 := mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_cosh x))
      (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x).le) (by positivity) (by norm_num)
    _ = 1 := by norm_num

end KacLimitSet2611
