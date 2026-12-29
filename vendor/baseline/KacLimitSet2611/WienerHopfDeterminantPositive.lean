import KacLimitSet2611.WienerHopfCompressionSpectrum
import KacLimitSet2611.WienerHopfFredholmBridge

/-! Strict positivity of the actual kernel Fredholm series on the full real interval q > -1.
For negative q a uniform exponential lower bound prevents the positive finite-rank
determinants from tending to zero. No large-window asymptotic is assumed here. -/

open Finset Filter Topology

namespace KacLimitSet2611

theorem sum_whCompressionEigenvalues_le (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    (∑ i, whCompressionEigenvalues L N i) ≤ L/Real.pi := by
  rw [sum_whCompressionEigenvalues]
  exact sum_le_hasSum (range N) (fun n _ => norm_nonneg _) (hasSum_norm_whRankOneTerm L hL)

theorem one_add_mul_pos_of_unit_interval (q x : ℝ) (hq : -1 < q)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 1+q*x := by
  by_cases hq0 : 0 ≤ q
  · have hh := mul_nonneg hq0 hx.1
    linarith
  · have hh := mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hq0)
    nlinarith

theorem log_one_add_mul_lower_of_nonpos (q x : ℝ) (hq : -1 < q) (hq0 : q ≤ 0)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (q/(1+q))*x ≤ Real.log (1+q*x) := by
  have h1 : 0 < 1+q := by linarith
  have h2 := one_add_mul_pos_of_unit_interval q x hq hx
  have hden : 1+q ≤ 1+q*x := by nlinarith [mul_le_mul_of_nonpos_left hx.2 hq0]
  have hnum : q*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0 hx.1
  calc
    _ = (q*x)/(1+q) := by ring
    _ ≤ (q*x)/(1+q*x) := by
      apply (div_le_div_iff₀ h1 h2).mpr
      exact mul_le_mul_of_nonpos_left hden hnum
    _ = 1-(1+q*x)⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos h2

theorem whGramSectionDet_pos_of_gt_neg_one (L q : ℝ) (hq : -1 < q) (N : ℕ) :
    0 < whGramSectionDet L q N := by
  rw [whGramSectionDet_eq_prod_eigenvalues]
  exact prod_pos (fun i _ => one_add_mul_pos_of_unit_interval q _ hq
    (whCompressionEigenvalues_mem_Icc L N i))

theorem log_whGramSectionDet_eq_sum (L q : ℝ) (hq : -1 < q) (N : ℕ) :
    Real.log (whGramSectionDet L q N) = ∑ i, Real.log (1+q*whCompressionEigenvalues L N i) := by
  rw [whGramSectionDet_eq_prod_eigenvalues, Real.log_prod]
  intro i _
  exact (one_add_mul_pos_of_unit_interval q _ hq (whCompressionEigenvalues_mem_Icc L N i)).ne'

theorem whGramSectionDet_log_lower_of_nonpos (L q : ℝ) (hL : 0 ≤ L)
    (hq : -1 < q) (hq0 : q ≤ 0) (N : ℕ) :
    (q/(1+q))*(L/Real.pi) ≤ Real.log (whGramSectionDet L q N) := by
  have hc : q/(1+q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hq0 (by linarith)
  calc
    _ ≤ (q/(1+q))*(∑ i, whCompressionEigenvalues L N i) :=
      mul_le_mul_of_nonpos_left (sum_whCompressionEigenvalues_le L hL N) hc
    _ = ∑ i, (q/(1+q))*whCompressionEigenvalues L N i := mul_sum _ _ _
    _ ≤ ∑ i, Real.log (1+q*whCompressionEigenvalues L N i) :=
      sum_le_sum (fun i _ => log_one_add_mul_lower_of_nonpos q _ hq hq0
        (whCompressionEigenvalues_mem_Icc L N i))
    _ = _ := (log_whGramSectionDet_eq_sum L q hq N).symm

theorem whGramSectionDet_lower_of_nonpos (L q : ℝ) (hL : 0 ≤ L)
    (hq : -1 < q) (hq0 : q ≤ 0) (N : ℕ) :
    Real.exp ((q/(1+q))*(L/Real.pi)) ≤ whGramSectionDet L q N := by
  have hh := Real.exp_le_exp.mpr (whGramSectionDet_log_lower_of_nonpos L q hL hq hq0 N)
  rwa [Real.exp_log (whGramSectionDet_pos_of_gt_neg_one L q hq N)] at hh

theorem whGramSectionDet_le_one_of_nonpos (L q : ℝ) (hq : -1 < q)
    (hq0 : q ≤ 0) (N : ℕ) : whGramSectionDet L q N ≤ 1 := by
  rw [whGramSectionDet_eq_prod_eigenvalues]
  apply prod_le_one
  · intro i _
    exact (one_add_mul_pos_of_unit_interval q _ hq (whCompressionEigenvalues_mem_Icc L N i)).le
  · intro i _
    have hh := mul_nonpos_of_nonpos_of_nonneg hq0 (whCompressionEigenvalues_mem_Icc L N i).1
    linarith

theorem whFredholmKernelSeries_bounds_of_nonpos (L q : ℝ) (hL : 0 ≤ L)
    (hq : -1 < q) (hq0 : q ≤ 0) :
    Real.exp ((q/(1+q))*(L/Real.pi)) ≤ whFredholmKernelSeries L q ∧
      whFredholmKernelSeries L q ≤ 1 := by
  have ht := tendsto_whGramSectionDet_to_kernelSeries L q hL
  exact ⟨ge_of_tendsto' ht (whGramSectionDet_lower_of_nonpos L q hL hq hq0),
    le_of_tendsto' ht (whGramSectionDet_le_one_of_nonpos L q hq hq0)⟩

theorem whFredholmKernelSeries_pos (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) :
    0 < whFredholmKernelSeries L q := by
  by_cases hq0 : 0 ≤ q
  · have hh := ge_of_tendsto' (tendsto_whGramSectionDet_to_kernelSeries L q hL)
      (whGramSectionDet_one_le L q hq0)
    linarith
  · exact (Real.exp_pos _).trans_le
      (whFredholmKernelSeries_bounds_of_nonpos L q hL hq (le_of_not_ge hq0)).1

theorem tendsto_log_whGramSectionDet_to_kernelSeries (L q : ℝ) (hL : 0 ≤ L) (hq : -1 < q) :
    Tendsto (fun N => Real.log (whGramSectionDet L q N)) atTop
      (𝓝 (Real.log (whFredholmKernelSeries L q))) :=
  (Real.continuousAt_log (whFredholmKernelSeries_pos L q hL hq).ne').tendsto.comp
    (tendsto_whGramSectionDet_to_kernelSeries L q hL)

theorem whFredholmKernelSeries_log_bounds_of_nonpos (L q : ℝ) (hL : 0 ≤ L)
    (hq : -1 < q) (hq0 : q ≤ 0) :
    (q/(1+q))*(L/Real.pi) ≤ Real.log (whFredholmKernelSeries L q) ∧
      Real.log (whFredholmKernelSeries L q) ≤ 0 := by
  have hb := whFredholmKernelSeries_bounds_of_nonpos L q hL hq hq0
  constructor
  · have hh := Real.log_le_log (Real.exp_pos _) hb.1
    rwa [Real.log_exp] at hh
  · simpa only [Real.log_one] using Real.log_le_log (whFredholmKernelSeries_pos L q hL hq) hb.2

theorem whFredholmKernelSeries_tilt_pos (L θ : ℝ) (hL : 0 ≤ L) :
    0 < whFredholmKernelSeries L (Real.exp (2*θ)-1) := by
  apply whFredholmKernelSeries_pos L _ hL
  linarith [Real.exp_pos (2*θ)]

end KacLimitSet2611
