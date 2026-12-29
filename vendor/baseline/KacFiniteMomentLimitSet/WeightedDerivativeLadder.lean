import KacFiniteMomentLimitSet.LocalOrderedRolle

set_option autoImplicit false

open Set

namespace KacFiniteMomentLimitSet

theorem exists_ordered_weighted_derivative_ladder_zeros
    (f w v : ℕ → ℝ → ℝ) {q h : ℕ} {a b : ℝ}
    (hD : ∀ k < q, ∀ x ∈ Icc a b,
      HasDerivAt (fun t => w k t * f k t) (v k x * f (k + 1) x) x)
    (hv : ∀ k < q, ∀ x ∈ Icc a b, v k x ≠ 0)
    {z : Fin h → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Icc a b)
    (hZero : ∀ i, f 0 (z i) = 0) (hq : q ≤ h) :
    ∃ u : Fin (h - q) → ℝ, StrictMono u ∧ (∀ i, u i ∈ Icc a b) ∧
      (∀ i, f q (u i) = 0) := by
  induction q with
  | zero => exact ⟨z, hz, hI, hZero⟩
  | succ q ih =>
    obtain ⟨u, hu, hUI, hUZero⟩ := ih (fun k hk => hD k (by omega))
      (fun k hk => hv k (by omega)) (by omega)
    have hEq : h - q = (h - (q + 1)) + 1 := by omega
    let u' (i : Fin ((h - (q + 1)) + 1)) := u (Fin.cast hEq.symm i)
    have hU' : StrictMono u' := fun _ _ hij => hu (by exact hij)
    obtain ⟨r, hr, hrI, hrZero⟩ := exists_ordered_local_derivative_zeros
      (hD q (by omega)) hU' (fun i => hUI (Fin.cast hEq.symm i))
      (fun i => by dsimp only [u']; rw [hUZero, mul_zero])
    refine ⟨r, hr, hrI, ?_⟩
    intro i
    exact (mul_eq_zero.mp (hrZero i)).resolve_left (hv q (by omega) (r i) (hrI i))

end KacFiniteMomentLimitSet
