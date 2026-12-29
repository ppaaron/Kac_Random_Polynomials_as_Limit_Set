import KacFiniteMomentLimitSet.SparseEuler

set_option autoImplicit false

/-! Sparse polynomials indexed by an arbitrary finite family, with cancellations
and repeated exponents permitted. -/

open Polynomial Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def sparsePolynomial {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ) : ℝ[X] :=
  ∑ i, Polynomial.monomial (n i) (c i)

theorem sparsePolynomial_eval {ι : Type*} [Fintype ι] (c : ι → ℝ) (n : ι → ℕ) (y : ℝ) :
    (sparsePolynomial c n).eval y = ∑ i, c i * y ^ n i := by
  simp only [sparsePolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

theorem sparsePolynomial_coeff_eq_zero {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (n : ι → ℕ) {j : ℕ}
    (hj : j ∉ Finset.univ.image n) : (sparsePolynomial c n).coeff j = 0 := by
  classical
  simp only [sparsePolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro h
  apply hj
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩

theorem kacPolynomial_coeff_natDegree (p : ℝ[X]) :
    KacLimitSet2611.kacPolynomial p.coeff p.natDegree = p := by
  classical
  ext i
  by_cases hi : i ≤ p.natDegree
  · exact KacLimitSet2611.kacPolynomial_coeff _ hi
  · have hzero : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [KacLimitSet2611.kacPolynomial, Polynomial.finset_sum_coeff, hi, hzero]

theorem sparsePolynomial_positive_root_bound {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (n : ι → ℕ) (r : ℝ) :
    KacLimitSet2611.realRootCount (sparsePolynomial c n) (Ioc 0 r) ≤ Fintype.card ι - 1 := by
  classical
  let p := sparsePolynomial c n
  let J := Finset.univ.image n
  have h := distinct_positive_roots_le_support_sub_one J p.coeff p.natDegree r
    (fun i _ hi => sparsePolynomial_coeff_eq_zero c n hi)
  rw [kacPolynomial_coeff_natDegree p] at h
  have hcard : J.card ≤ Fintype.card ι := by
    exact (Finset.card_image_le).trans_eq (Finset.card_univ)
  exact h.trans (Nat.sub_le_sub_right hcard 1)

end KacFiniteMomentLimitSet
