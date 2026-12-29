import KacFiniteMomentLimitSet.EulerTransportDerivative
import KacFiniteMomentLimitSet.GaussianSechHigherJets

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Set Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem eulerTransportCoefficientDerivative_above_order (j q : ℕ) (h : j < q) (u : ℝ) :
    eulerTransportCoefficientDerivative j q u = 0 := by
  have hZero : eulerTransportCoefficient j q = (fun _ : ℝ => 0) :=
    funext (eulerTransportCoefficient_above_order j q h)
  have hDeriv := hasDerivAt_eulerTransportCoefficient j q u
  rw [hZero] at hDeriv
  exact hDeriv.unique (hasDerivAt_const u 0)

theorem eulerTransportCoefficient_sum_succ (j : ℕ) (u : ℝ) :
    (∑ q ∈ range (j + 2), eulerTransportCoefficient (j + 1) q u • gaussianSechHigherJetL2 q u) =
      (Real.tanh u * Real.cosh u ^ 2) •
        (∑ q ∈ range (j + 1),
          (eulerTransportCoefficient j q u • gaussianSechHigherJetL2 (q + 1) u +
            eulerTransportCoefficientDerivative j q u • gaussianSechHigherJetL2 q u)) := by
  simp_rw [eulerTransportCoefficient_succ, add_smul]
  rw [sum_add_distrib]
  have hFirst :
      (∑ q ∈ range (j + 2), ((Real.tanh u * Real.cosh u ^ 2) *
        eulerTransportCoefficientDerivative j q u) • gaussianSechHigherJetL2 q u) =
      (∑ q ∈ range (j + 1), ((Real.tanh u * Real.cosh u ^ 2) *
        eulerTransportCoefficientDerivative j q u) • gaussianSechHigherJetL2 q u) := by
    rw [show j + 2 = (j + 1) + 1 by omega, sum_range_succ,
      eulerTransportCoefficientDerivative_above_order j (j + 1) (by omega), mul_zero, zero_smul, add_zero]
  rw [hFirst]
  have hSecond :
      (∑ q ∈ range (j + 2), (if q = 0 then 0 else
        (Real.tanh u * Real.cosh u ^ 2) * eulerTransportCoefficient j (q - 1) u) • gaussianSechHigherJetL2 q u) =
      (∑ q ∈ range (j + 1), ((Real.tanh u * Real.cosh u ^ 2) *
        eulerTransportCoefficient j q u) • gaussianSechHigherJetL2 (q + 1) u) := by
    rw [show j + 2 = (j + 1) + 1 by omega, sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ite_true, zero_smul, add_zero]
  rw [hSecond, smul_sum]
  simp only [smul_add, smul_smul, sum_add_distrib]
  exact add_comm _ _

theorem polynomialGaussianSeriesL2_monomial_jets (j : ℕ) {u : ℝ} (hu : 0 < u) :
    polynomialGaussianSeriesL2 (X ^ j) u =
      ∑ q ∈ range (j + 1), eulerTransportCoefficient j q u • gaussianSechHigherJetL2 q u := by
  induction j generalizing u with
  | zero =>
    simp only [pow_zero, Nat.zero_add, sum_range_one, eulerTransportCoefficient,
      eulerTransportPolynomial, ite_true, eval_one, mul_one, pow_one, Nat.mul_zero]
    change polynomialGaussianSeriesL2 1 u = Real.cosh u • gaussianSechL2 u
    rw [gaussianSechL2_eq_raw_series, smul_smul, mul_inv_cancel₀ (Real.cosh_pos u).ne', one_smul]
  | succ j ih =>
    have hSum := HasDerivAt.fun_sum (u := range (j + 1))
      (fun q _ => (hasDerivAt_eulerTransportCoefficient j q u).smul
        (hasDerivAt_gaussianSechHigherJetL2 q hu))
    have hEq : polynomialGaussianSeriesL2 (X ^ j) =ᶠ[𝓝 u]
        (fun t => ∑ q ∈ range (j + 1), eulerTransportCoefficient j q t • gaussianSechHigherJetL2 q t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      exact ih ht
    have hDeriv := (hSum.congr_of_eventuallyEq hEq).unique
      (hasDerivAt_polynomialGaussianSeriesL2_euler (X ^ j) hu)
    rw [← pow_succ] at hDeriv
    rw [eulerTransportCoefficient_sum_succ, hDeriv, smul_smul]
    have hScalar : (Real.tanh u * Real.cosh u ^ 2) *
        ((Real.cosh u)⁻¹ ^ 2 / Real.tanh u) = 1 := by
      have hy : Real.tanh u ≠ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact (div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)).ne'
      field_simp
    rw [hScalar, one_smul]

end KacFiniteMomentLimitSet
