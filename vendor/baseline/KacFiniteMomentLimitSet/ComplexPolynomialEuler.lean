import KacFiniteMomentLimitSet.ComplexEulerTransportJets
import KacFiniteMomentLimitSet.FilteredPerturbationOperator

set_option autoImplicit false

open Polynomial Finset

namespace KacFiniteMomentLimitSet

noncomputable def complexPolynomialTanhEuler (k : ℕ) (P : ℝ[X]) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (k + 1), (P.coeff j : ℂ) * complexTanhEulerIteration j f z

theorem complexPolynomialTanhEuler_cosh_jets (k : ℕ) (P : ℝ[X]) {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H z) (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k P (fun w => Complex.cosh w * H w) z =
      ∑ q ∈ range (k + 1), (∑ j ∈ range (k + 1),
        (P.coeff j : ℂ) * complexEulerTransportCoefficient j q z) * iteratedDeriv q H z := by
  have hMono (j : ℕ) (hj : j ∈ range (k + 1)) :
      complexTanhEulerIteration j (fun w => Complex.cosh w * H w) z =
        ∑ q ∈ range (k + 1), complexEulerTransportCoefficient j q z * iteratedDeriv q H z := by
    rw [complexTanhEulerIteration_cosh_jets j hH hc]
    apply sum_subset (range_mono (by simp only [Finset.mem_range] at hj; omega))
    intro q _ hq
    have hjq : j < q := by simp only [Finset.mem_range] at hq; omega
    rw [complexEulerTransportCoefficient_above_order j q hjq, zero_mul]
  unfold complexPolynomialTanhEuler
  calc
    _ = ∑ j ∈ range (k + 1), (P.coeff j : ℂ) *
        ∑ q ∈ range (k + 1), complexEulerTransportCoefficient j q z * iteratedDeriv q H z :=
      sum_congr rfl (fun j hj => congrArg ((P.coeff j : ℂ) * ·) (hMono j hj))
    _ = _ := by
      simp only [mul_sum, mul_assoc, sum_mul]
      exact sum_comm

theorem filteredJetPerturbation_eq_polynomialEuler (k : ℕ) (P : ℝ[X]) {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H z) (hc : Complex.cosh z ≠ 0) :
    filteredJetPerturbation k P H z =
      complexPolynomialTanhEuler k P (fun w => Complex.cosh w * H w) z /
        Complex.sqrt (filteredComplexVariance P z) := by
  rw [complexPolynomialTanhEuler_cosh_jets k P hH hc, sum_div]
  unfold filteredJetPerturbation
  rw [Fin.sum_univ_eq_sum_range (fun q => filteredComplexJetCoefficient k P q z * iteratedDeriv q H z) (k + 1)]
  apply sum_congr rfl
  intro q _
  dsimp only [filteredComplexJetCoefficient]
  ring

end KacFiniteMomentLimitSet
