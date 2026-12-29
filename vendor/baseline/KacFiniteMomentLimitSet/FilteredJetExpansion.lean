import KacFiniteMomentLimitSet.EulerTransportJets
import KacFiniteMomentLimitSet.PolynomialGaussianLinearity

set_option autoImplicit false

open Polynomial MeasureTheory KacLimitSet2611 Finset

namespace KacFiniteMomentLimitSet

noncomputable def filteredJetCoefficient (k : ℕ) (P : ℝ[X]) (q : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt (filteredGaussianVariance P u))⁻¹ *
    ∑ j ∈ range (k + 1), P.coeff j * eulerTransportCoefficient j q u

theorem polynomialGaussianSeriesL2_eq_jet_sum (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k)
    {u : ℝ} (hu : 0 < u) :
    polynomialGaussianSeriesL2 P u =
      ∑ q ∈ range (k + 1), (∑ j ∈ range (k + 1), P.coeff j * eulerTransportCoefficient j q u) •
        gaussianSechHigherJetL2 q u := by
  rw [polynomialGaussianSeriesL2_eq_monomial_sum k P hP u]
  have hMono (j : ℕ) (hj : j ∈ range (k + 1)) :
      polynomialGaussianSeriesL2 (X ^ j) u =
        ∑ q ∈ range (k + 1), eulerTransportCoefficient j q u • gaussianSechHigherJetL2 q u := by
    rw [polynomialGaussianSeriesL2_monomial_jets j hu]
    apply sum_subset (range_mono (by simp only [mem_range] at hj; omega))
    intro q _ hq
    have hjq : j < q := by simp only [mem_range] at hq; omega
    rw [eulerTransportCoefficient_above_order j q hjq, zero_smul]
  calc
    _ = ∑ j ∈ range (k + 1), P.coeff j •
        ∑ q ∈ range (k + 1), eulerTransportCoefficient j q u • gaussianSechHigherJetL2 q u :=
      sum_congr rfl (fun j hj => congrArg (P.coeff j • ·) (hMono j hj))
    _ = _ := by
      simp_rw [smul_sum, smul_smul, sum_smul]
      exact sum_comm

theorem filteredGaussianProcessL2_eq_jet_sum (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k)
    {u : ℝ} (hu : 0 < u) :
    filteredGaussianProcessL2 P u =
      ∑ q : Fin (k + 1), filteredJetCoefficient k P q.val u • gaussianSechHigherJetL2 q.val u := by
  rw [filteredGaussianProcessL2_eq_smul, polynomialGaussianSeriesL2_eq_jet_sum k P hP hu,
    smul_sum]
  simp only [smul_smul, filteredJetCoefficient]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

end KacFiniteMomentLimitSet
