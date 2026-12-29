import Mathlib

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem polynomial_geometric_remainder_bound (P : ℂ[X]) {C m : ℝ}
    (hC : 0 ≤ C) (hm : 0 ≤ m) (hCoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ C * m ^ k)
    (q : ℕ) (w : ℂ) (hSmall : m * ‖w‖ ≤ 1 / 2) :
    ‖P.eval w - ∑ k ∈ range (q + 1), P.coeff k * w ^ k‖ ≤ 2 * C * (m * ‖w‖) ^ (q + 1) := by
  let r := m * ‖w‖
  have hr : 0 ≤ r := mul_nonneg hm (norm_nonneg w)
  have hGeom : (∑ i ∈ range (P.natDegree + 1), r ^ i) ≤ 2 := by
    refine (sum_le_sum (fun i _ => pow_le_pow_left₀ hr hSmall i)).trans (sum_geometric_two_le _)
  have hEval : P.eval w = ∑ k ∈ range ((q + 1) + (P.natDegree + 1)), P.coeff k * w ^ k :=
    P.eval_eq_sum_range' (by omega) w
  rw [hEval, sum_range_add, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ range (P.natDegree + 1), ‖P.coeff (q + 1 + i) * w ^ (q + 1 + i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (P.natDegree + 1), C * r ^ (q + 1) * r ^ i := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_pow]
      calc
        _ ≤ (C * m ^ (q + 1 + i)) * ‖w‖ ^ (q + 1 + i) :=
          mul_le_mul_of_nonneg_right (hCoeff _) (by positivity)
        _ = C * r ^ (q + 1) * r ^ i := by dsimp only [r]; rw [pow_add, mul_pow, mul_pow]; ring
    _ = (C * r ^ (q + 1)) * ∑ i ∈ range (P.natDegree + 1), r ^ i := (mul_sum _ _ _).symm
    _ ≤ (C * r ^ (q + 1)) * 2 := mul_le_mul_of_nonneg_left hGeom (mul_nonneg hC (pow_nonneg hr _))
    _ = _ := by dsimp only [r]; ring

noncomputable def polynomialTaylorTruncation {R : Type*} [CommRing R] (P : R[X]) (c : R) (q : ℕ) : R[X] :=
  ∑ k ∈ range (q + 1), Polynomial.C ((P.taylor c).coeff k) * (Polynomial.X - Polynomial.C c) ^ k

theorem polynomialTaylorTruncation_eval {R : Type*} [CommRing R] (P : R[X]) (c : R) (q : ℕ) (y : R) :
    (polynomialTaylorTruncation P c q).eval y = ∑ k ∈ range (q + 1), (P.taylor c).coeff k * (y - c) ^ k := by
  simp only [polynomialTaylorTruncation, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]

theorem polynomialTaylorTruncation_natDegree {R : Type*} [CommRing R] (P : R[X]) (c : R) (q : ℕ) :
    (polynomialTaylorTruncation P c q).natDegree ≤ q := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hTerm : (Polynomial.C ((P.taylor c).coeff k) * (Polynomial.X - Polynomial.C c) ^ k).natDegree ≤ k := by
    apply Polynomial.natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le k (Polynomial.natDegree_X_sub_C_le c)
  exact hTerm.trans (by have hh := mem_range.mp hk; omega)

theorem polynomialTaylorTruncation_map {R S : Type*} [CommRing R] [CommRing S]
    (P : R[X]) (c : R) (q : ℕ) (f : R →+* S) :
    (polynomialTaylorTruncation P c q).map f = polynomialTaylorTruncation (P.map f) (f c) q := by
  have hTaylor : (P.taylor c).map f = (P.map f).taylor (f c) := Polynomial.map_taylor P c f
  unfold polynomialTaylorTruncation
  rw [← hTaylor]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.coeff_map]

end KacSecondMomentLimitSet
