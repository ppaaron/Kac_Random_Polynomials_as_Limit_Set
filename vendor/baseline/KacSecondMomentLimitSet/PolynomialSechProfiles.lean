import KacSecondMomentLimitSet.RealSechSections
import KacFiniteMomentLimitSet.SparseSmallTubePerturbation
import KacFiniteMomentLimitSet.SparseFixedGridCover

set_option autoImplicit false

open Polynomial Set Finset KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def polynomialSechProfile (P : ℝ[X]) (u : ℝ) : ℝ :=
  (Real.cosh u)⁻¹ * P.eval (Real.tanh u)

noncomputable def complexPolynomialSechProfile (P : ℝ[X]) (z : ℂ) : ℂ :=
  (Complex.cosh z)⁻¹ * P.eval₂ Complex.ofRealHom (Complex.tanh z)

theorem complexPolynomialSechProfile_ofReal (P : ℝ[X]) (u : ℝ) :
    complexPolynomialSechProfile P (u : ℂ) = (polynomialSechProfile P u : ℂ) :=
  real_polynomial_sech_section_ofReal P u

theorem polynomial_eq_fixed_sparse {q : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ q) :
    P = sparsePolynomial (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) := by
  rw [sparsePolynomial, Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (P.coeff i))]
  exact P.as_sum_range' (q + 1) (by omega)

theorem polynomialSechProfile_eq_fixed_sparse {q : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ q) (u : ℝ) :
    polynomialSechProfile P u = sparseTanhProfile (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) u := by
  dsimp only [polynomialSechProfile, sparseTanhProfile]
  rw [← polynomial_eq_fixed_sparse P hP]

theorem complexPolynomialSechProfile_eq_fixed_sparse {q : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ q) (z : ℂ) :
    complexPolynomialSechProfile P z = sparseComplexTanhProfile (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) z := by
  have hEval := congrArg (fun Q : ℝ[X] => Q.eval₂ Complex.ofRealHom (Complex.tanh z)) (polynomial_eq_fixed_sparse P hP)
  simp only [sparsePolynomial, Polynomial.eval₂_finset_sum, Polynomial.eval₂_monomial,
    Complex.ofRealHom_eq_coe] at hEval
  exact congrArg (fun v : ℂ => (Complex.cosh z)⁻¹ * v) hEval

theorem fixed_degree_profile_transition_cover {q N : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ q)
    {a r d : ℝ} (ha : 2 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∃ B : Finset (Fin N),
      (B.card : ℝ) ≤ (4 * ((q : ℝ) + 1) ^ 2 + 1) * (128 * ((q : ℝ) + 1) * (1 + r) + 2 * d + 2) ∧
      ∀ i : Fin N, i ∉ B →
        (∀ u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1 + d), |polynomialSechProfile P u| < Real.exp (-r)) ∨
        (∀ u ∈ Icc (a + (i.val : ℝ)) (a + (i.val : ℝ) + 1 + d), Real.exp r < |polynomialSechProfile P u|) := by
  have hh := sparse_transition_fixed_grid_cover (N := N) (Nat.succ_pos q)
    (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) ha (by norm_num : (0 : ℝ) < 1) hr hd
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, div_one, realIntervalCellLeft, one_mul,
    ← polynomialSechProfile_eq_fixed_sparse P hP] using hh

theorem fixed_degree_small_real_profile_tube {q : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ q)
    {a l ρ M : ℝ} (ha : 2 ≤ a) (hρ : ρ ≤ 1 / 1000) (hM : 0 ≤ M)
    (hSmall : ∀ u ∈ Icc a (a + l + 2), |polynomialSechProfile P u| ≤ M) :
    AnalyticOnNhd ℂ (complexPolynomialSechProfile P) (closedRealTube a (a + l) ρ) ∧
      ∀ z ∈ closedRealTube a (a + l) ρ,
        ‖complexPolynomialSechProfile P z‖ ≤ sparseComplexInterpolationConstant (q + 1) * M := by
  have hSmall' : ∀ u ∈ Icc a (a + l + 2),
      |sparseTanhProfile (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) u| ≤ M := by
    simpa only [← polynomialSechProfile_eq_fixed_sparse P hP] using hSmall
  have hh := sparse_small_forward_tube (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) ha hρ hM hSmall'
  have hEq : complexPolynomialSechProfile P =
      sparseComplexTanhProfile (fun i : Fin (q + 1) => P.coeff i.val) (fun i => i.val) :=
    funext (complexPolynomialSechProfile_eq_fixed_sparse P hP)
  rwa [← hEq] at hh

end KacSecondMomentLimitSet
