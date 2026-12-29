import KacLimitSet2611.WienerHopfFredholmCoefficient

/-! The actual Fredholm kernel series is absolutely convergent for every real tilt.
Finite feature-kernel series converge to it by proved dominated integral and sum exchanges. -/

open MeasureTheory Filter Finset
open scoped Topology

namespace KacLimitSet2611

theorem hasSum_real_exp_factorial (z : ℝ) :
    HasSum (fun k : ℕ => z^k/(k.factorial : ℝ)) (Real.exp z) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z

theorem whFredholmTerm_abs_le (L q : ℝ) (hL : 0 ≤ L) (k : ℕ) :
    |q^k*whFredholmCoeff L k| ≤ (|q| * L/Real.pi)^k/(k.factorial : ℝ) := by
  obtain ⟨h0,h1⟩ := whFredholmCoeff_bounds L hL k
  rw [abs_mul, abs_pow, abs_of_nonneg h0]
  apply (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg q) k)).trans_eq
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

theorem whSectionFredholmTerm_abs_le (L q : ℝ) (hL : 0 ≤ L) (N k : ℕ) :
    |q^k*whSectionFredholmCoeff L N k| ≤ (|q| * L/Real.pi)^k/(k.factorial : ℝ) := by
  obtain ⟨h0,h1⟩ := whSectionFredholmCoeff_bounds L hL N k
  rw [abs_mul, abs_pow, abs_of_nonneg h0]
  apply (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg q) k)).trans_eq
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

theorem summable_whFredholmTerms (L q : ℝ) (hL : 0 ≤ L) :
    Summable (fun k => q^k*whFredholmCoeff L k) := by
  apply (Real.summable_pow_div_factorial (|q| * L/Real.pi)).of_norm_bounded
  intro k
  simpa only [Real.norm_eq_abs] using whFredholmTerm_abs_le L q hL k

theorem summable_abs_whFredholmTerms (L q : ℝ) (hL : 0 ≤ L) :
    Summable (fun k => |q^k*whFredholmCoeff L k|) := (summable_whFredholmTerms L q hL).abs

theorem summable_whSectionFredholmTerms (L q : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    Summable (fun k => q^k*whSectionFredholmCoeff L N k) := by
  apply (Real.summable_pow_div_factorial (|q| * L/Real.pi)).of_norm_bounded
  intro k
  simpa only [Real.norm_eq_abs] using whSectionFredholmTerm_abs_le L q hL N k

noncomputable def whFredholmKernelSeries (L q : ℝ) : ℝ := ∑' k, q^k*whFredholmCoeff L k

noncomputable def whSectionFredholmSeries (L q : ℝ) (N : ℕ) : ℝ :=
  ∑' k, q^k*whSectionFredholmCoeff L N k

theorem whFredholmKernelSeries_abs_le (L q : ℝ) (hL : 0 ≤ L) :
    |whFredholmKernelSeries L q| ≤ Real.exp (|q| * L/Real.pi) := by
  simpa only [Real.norm_eq_abs] using (summable_whFredholmTerms L q hL).hasSum.norm_le_of_bounded
    (hasSum_real_exp_factorial (|q| * L/Real.pi)) (fun k => by
      simpa only [Real.norm_eq_abs] using whFredholmTerm_abs_le L q hL k)

theorem whFredholmKernelSeries_one_le (L q : ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) :
    1 ≤ whFredholmKernelSeries L q := by
  have hh := (summable_whFredholmTerms L q hL).sum_le_tsum {0}
    (fun k _ => mul_nonneg (pow_nonneg hq k) (whFredholmCoeff_bounds L hL k).1)
  simpa only [sum_singleton, pow_zero, one_mul, whFredholmCoeff_zero] using hh

theorem whFredholmKernelSeries_zero_tilt (L : ℝ) : whFredholmKernelSeries L 0 = 1 := by
  unfold whFredholmKernelSeries
  rw [tsum_eq_single 0]
  · simp [whFredholmCoeff_zero]
  · intro k hk
    simp [zero_pow hk]

/-- Both the integral and infinite sum limits have been justified; no finite-rank
determinant/series identity is used as a hypothesis here. -/
theorem tendsto_whSectionFredholmSeries (L q : ℝ) (hL : 0 ≤ L) :
    Tendsto (whSectionFredholmSeries L q) atTop (𝓝 (whFredholmKernelSeries L q)) := by
  have hh := tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (|q| * L/Real.pi))
    (fun k => (tendsto_whSectionFredholmCoeff L k).const_mul (q^k))
    (Eventually.of_forall (fun N k => by
      simpa only [Real.norm_eq_abs] using whSectionFredholmTerm_abs_le L q hL N k))
  simpa only [whSectionFredholmSeries, whFredholmKernelSeries, tsum_apply] using hh

end KacLimitSet2611
