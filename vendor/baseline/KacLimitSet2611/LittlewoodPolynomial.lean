import Mathlib

/-! A finite symmetric sign polynomial over an arbitrary coefficient
ring. The same coefficient bits are used in every modular reduction. -/
open Finset Polynomial

namespace KacLimitSet2611

def signCoefficient (R : Type*) [One R] [Neg R] (b : Bool) : R :=
  if b then 1 else -1

noncomputable def signPolynomialOfBool (R : Type*) [Ring R] {N : ℕ}
    (u : Fin N → Bool) : R[X] :=
  ∑ j : Fin N, C (signCoefficient R (u j))*X^j.val

theorem signPolynomialOfBool_map {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) {N : ℕ} (u : Fin N → Bool) :
    (signPolynomialOfBool R u).map f=signPolynomialOfBool S u := by
  simp only [signPolynomialOfBool,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,map_X]
  apply sum_congr rfl
  intro j _
  cases u j <;> simp [signCoefficient]

theorem signPolynomialOfBool_coeff {R : Type*} [Ring R] {N : ℕ}
    (u : Fin N → Bool) (j : Fin N) :
    (signPolynomialOfBool R u).coeff j.val=signCoefficient R (u j) := by
  classical
  simp only [signPolynomialOfBool,finset_sum_coeff,coeff_C_mul_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    have hij : j.val≠i.val := fun h => hi (Fin.ext h.symm)
    simp [hij]
  · exact fun h => False.elim (h (mem_univ _))

theorem signPolynomialOfBool_natDegree {R : Type*} [Ring R] [Nontrivial R] {N : ℕ}
    (hN : 0<N) (u : Fin N → Bool) :
    (signPolynomialOfBool R u).natDegree=N-1 := by
  apply le_antisymm
  · unfold signPolynomialOfBool
    exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have hj := j.isLt; omega))
  · have htop : N-1<N := by omega
    apply le_natDegree_of_ne_zero
    rw [show (signPolynomialOfBool R u).coeff (N-1)=signCoefficient R (u ⟨N-1,htop⟩) from
      signPolynomialOfBool_coeff u ⟨N-1,htop⟩]
    cases u ⟨N-1,htop⟩ <;> simp [signCoefficient]

end KacLimitSet2611
