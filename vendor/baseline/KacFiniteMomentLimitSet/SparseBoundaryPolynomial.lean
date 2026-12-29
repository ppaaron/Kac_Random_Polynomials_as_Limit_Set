import KacFiniteMomentLimitSet.SparsePolynomial

set_option autoImplicit false

/-! A finite sparse polynomial controls every nonzero level of
sech(u) S(tanh u). This gives an alternative finite-cover route to B.16. -/

open Polynomial Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def boundaryExponent {k : ℕ} (n : Fin k → ℕ) : Option ((Fin k × Fin k) × Bool) → ℕ
  | none => 0
  | some (p, b) => if b then n p.1 + n p.2 + 2 else n p.1 + n p.2

noncomputable def boundaryCoefficient {k : ℕ} (c : Fin k → ℝ) (A : ℝ) :
    Option ((Fin k × Fin k) × Bool) → ℝ
  | none => -A
  | some (p, b) => if b then -(c p.1 * c p.2) else c p.1 * c p.2

noncomputable def sparseBoundaryPolynomial {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (A : ℝ) : ℝ[X] :=
  (1 - Polynomial.X ^ 2) * (sparsePolynomial c n) ^ 2 - Polynomial.C A

theorem boundary_bool_sum {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (A y : ℝ) (i j : Fin k) :
    (∑ b : Bool, boundaryCoefficient c A (some ((i, j), b)) *
      y ^ boundaryExponent n (some ((i, j), b))) =
        (c i * c j) * y ^ (n i + n j) - (c i * c j) * y ^ (n i + n j + 2) := by
  simp [Fintype.sum_bool, boundaryCoefficient, boundaryExponent]
  <;> ring

theorem sparseBoundaryPolynomial_representation {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) (A : ℝ) :
    sparseBoundaryPolynomial c n A = sparsePolynomial (boundaryCoefficient c A) (boundaryExponent n) := by
  apply Polynomial.funext
  intro y
  have hPair : (∑ i : Fin k, ∑ j : Fin k,
      ((c i * c j) * y ^ (n i + n j) - (c i * c j) * y ^ (n i + n j + 2))) =
        (1 - y ^ 2) * (∑ i : Fin k, c i * y ^ n i) ^ 2 := by
    simp only [pow_add, pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [sparseBoundaryPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
    sparsePolynomial_eval]
  rw [Fintype.sum_option]
  rw [show boundaryCoefficient c A none = -A from rfl,
    show boundaryExponent n none = 0 from rfl, pow_zero, mul_one]
  simp only [Fintype.sum_prod_type]
  simp_rw [boundary_bool_sum]
  rw [hPair]
  ring

theorem sparseBoundaryPolynomial_eval_one {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) (A : ℝ) :
    (sparseBoundaryPolynomial c n A).eval 1 = -A := by
  simp [sparseBoundaryPolynomial]

theorem sparseBoundaryPolynomial_ne_zero {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) {A : ℝ} (hA : 0 < A) :
    sparseBoundaryPolynomial c n A ≠ 0 := by
  intro h
  have he := sparseBoundaryPolynomial_eval_one c n A
  rw [h, Polynomial.eval_zero] at he
  linarith

theorem sparseBoundaryPolynomial_positive_roots {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) (A r : ℝ) :
    KacLimitSet2611.realRootCount (sparseBoundaryPolynomial c n A) (Ioc 0 r) ≤ 2 * k ^ 2 := by
  rw [sparseBoundaryPolynomial_representation]
  have h := sparsePolynomial_positive_root_bound (boundaryCoefficient c A) (boundaryExponent n) r
  have hCard : Fintype.card (Option ((Fin k × Fin k) × Bool)) - 1 = 2 * k ^ 2 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.add_sub_cancel]
    ring
  rwa [hCard] at h

end KacFiniteMomentLimitSet
