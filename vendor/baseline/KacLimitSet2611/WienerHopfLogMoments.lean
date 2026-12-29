import KacLimitSet2611.LogWeightedApproximation
import KacLimitSet2611.WienerHopfPowerBridge

/-! The actual log Fredholm series is uniformly approximated by finite linear
combinations of actual closed-chain kernel moments, with error epsilon*L/pi. -/

open Finset Polynomial MeasureTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def whMomentPolynomial (L : ℝ) (p : ℝ[X]) : ℝ :=
  ∑ n ∈ p.support, p.coeff n*whWindowPowerMoment L n

noncomputable def whSectionMomentPolynomial (L : ℝ) (N : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ n ∈ p.support, p.coeff n*whSectionPowerMoment L N n

theorem tendsto_whSectionMomentPolynomial (L : ℝ) (p : ℝ[X]) :
    Tendsto (fun N => whSectionMomentPolynomial L N p) atTop (𝓝 (whMomentPolynomial L p)) := by
  apply tendsto_finset_sum
  intro n _
  exact (tendsto_whSectionPowerMoment L n).const_mul _

theorem whSectionLog_polynomial_error (L q ε : ℝ) (hL : 0 ≤ L) (hq : -1 < q) (hε : 0 ≤ ε)
    (p : ℝ[X]) (hp : ∀ t ∈ Icc (0 : ℝ) 1, |Real.log (1+q*t)-t*p.eval t| ≤ ε*t) (N : ℕ) :
    |Real.log (whGramSectionDet L q N)-whSectionMomentPolynomial L N p| ≤ ε*(L/Real.pi) := by
  rw [log_whGramSectionDet_eq_sum L q hq N]
  unfold whSectionMomentPolynomial
  simp_rw [whSectionPowerMoment_eq_spectral_sum]
  exact (sum_log_polynomial_error q ε p (whCompressionEigenvalues L N)
    (whCompressionEigenvalues_mem_Icc L N) hp).trans
      (mul_le_mul_of_nonneg_left (sum_whCompressionEigenvalues_le L hL N) hε)

theorem whLogDet_polynomial_error (L q ε : ℝ) (hL : 0 ≤ L) (hq : -1 < q) (hε : 0 ≤ ε)
    (p : ℝ[X]) (hp : ∀ t ∈ Icc (0 : ℝ) 1, |Real.log (1+q*t)-t*p.eval t| ≤ ε*t) :
    |Real.log (whFredholmKernelSeries L q)-whMomentPolynomial L p| ≤ ε*(L/Real.pi) := by
  apply le_of_tendsto' (((tendsto_log_whGramSectionDet_to_kernelSeries L q hL hq).sub
    (tendsto_whSectionMomentPolynomial L p)).abs)
  exact whSectionLog_polynomial_error L q ε hL hq hε p hp

theorem exists_whLogDet_polynomial_approx (q : ℝ) (hq : -1 < q) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ L : ℝ, 0 ≤ L →
      |Real.log (whFredholmKernelSeries L q)-whMomentPolynomial L p| ≤ ε*(L/Real.pi) := by
  obtain ⟨p,hp⟩ := exists_polynomial_log_weighted_approx q hq ε hε
  exact ⟨p, fun L hL => whLogDet_polynomial_error L q ε hL hq hε.le p hp⟩

theorem whNormalizedLogDet_polynomial_error (L q ε : ℝ) (hL : 0 < L) (hq : -1 < q)
    (hε : 0 ≤ ε) (p : ℝ[X])
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, |Real.log (1+q*t)-t*p.eval t| ≤ ε*t) :
    |Real.log (whFredholmKernelSeries L q)/L-whMomentPolynomial L p/L| ≤ ε/Real.pi := by
  rw [← sub_div, abs_div, abs_of_pos hL]
  have hh := div_le_div_of_nonneg_right (whLogDet_polynomial_error L q ε hL.le hq hε p hp) hL.le
  convert hh using 1
  field_simp

end KacLimitSet2611
