import KacFiniteMomentLimitSet.KacLogWeightedDelete
import KacFiniteMomentLimitSet.LocalOrderedRolle
import KacFiniteMomentLimitSet.FiniteExponentFilterBounds

set_option autoImplicit false

open Finset Set Polynomial KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1400000 in
theorem exists_finite_filtered_log_root_witness
    (E : Finset ℕ) (ξ : ℕ → ℝ) (n : ℕ) {m : ℕ} {a b : ℝ}
    {z : Fin m → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Icc a b)
    (hZero : ∀ i, kacLogCoordinateEval ξ n (z i) = 0) (hE : E.card ≤ m) :
    ∃ u : Fin (m - E.card) → ℝ, StrictMono u ∧ (∀ i, u i ∈ Icc a b) ∧
      (∀ i, kacLogCoordinateEval (fun j => (finiteExponentFilter E).eval (j : ℝ) * ξ j) n (u i) = 0) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨z, hz, hI, ?_⟩
    intro i
    simpa only [finiteExponentFilter, Finset.prod_empty, Polynomial.eval_one, one_mul] using hZero i
  | @insert c E hc ih =>
    have hCard : (insert c E).card = E.card + 1 := Finset.card_insert_of_notMem hc
    have hE' : E.card ≤ m := by omega
    obtain ⟨u, hu, hUI, hUZero⟩ := ih hE'
    have hEq : m - E.card = (m - (insert c E).card) + 1 := by omega
    let u' (i : Fin ((m - (insert c E).card) + 1)) := u (Fin.cast hEq.symm i)
    have hU' : StrictMono u' := fun _ _ hij => hu (by exact hij)
    let ψ (j : ℕ) := (finiteExponentFilter E).eval (j : ℝ) * ξ j
    have hD (x : ℝ) (_ : x ∈ Icc a b) := hasDerivAt_exp_mul_kacLogCoordinateEval (c : ℝ) ψ n x
    obtain ⟨r, hr, hrI, hrZero⟩ := exists_ordered_local_derivative_zeros hD hU'
      (fun i => hUI (Fin.cast hEq.symm i))
      (fun i => by dsimp only [u', ψ]; rw [hUZero, mul_zero])
    have hCoeff : (fun j : ℕ => (finiteExponentFilter (insert c E)).eval (j : ℝ) * ξ j) =
        logEulerDeleteCoefficient (c : ℝ) ψ := by
      funext j
      rw [finiteExponentFilter_eval, Finset.prod_insert hc]
      dsimp only [logEulerDeleteCoefficient, ψ]
      rw [finiteExponentFilter_eval]
      ring
    refine ⟨r, hr, hrI, ?_⟩
    intro i
    rw [hCoeff]
    exact (mul_eq_zero.mp (hrZero i)).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _))

theorem exists_finite_filtered_log_root_witness_of_capacity
    (E : Finset ℕ) (ξ : ℕ → ℝ) (n : ℕ) {m q : ℕ} {a b : ℝ}
    {z : Fin m → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Icc a b)
    (hZero : ∀ i, kacLogCoordinateEval ξ n (z i) = 0) (hCapacity : E.card + q ≤ m) :
    ∃ u : Fin q → ℝ, StrictMono u ∧ (∀ i, u i ∈ Icc a b) ∧
      (∀ i, kacLogCoordinateEval (fun j => (finiteExponentFilter E).eval (j : ℝ) * ξ j) n (u i) = 0) := by
  obtain ⟨u, hu, hUI, hUZero⟩ := exists_finite_filtered_log_root_witness E ξ n hz hI hZero (by omega)
  have hq : q ≤ m - E.card := by omega
  refine ⟨fun i => u (Fin.castLE hq i), ?_, fun i => hUI (Fin.castLE hq i), fun i => hUZero (Fin.castLE hq i)⟩
  intro i j hij
  exact hu (by exact hij)

end KacFiniteMomentLimitSet
