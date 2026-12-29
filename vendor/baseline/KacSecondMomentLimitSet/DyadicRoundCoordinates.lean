import Mathlib

set_option autoImplicit false

open Finset

namespace KacSecondMomentLimitSet

def dyadicRoundCoordinates (i : ℕ) : Finset ℕ := Finset.Ico (2^(i+1)) (2^(i+2))

theorem dyadic_round_coordinates_disjoint : Pairwise (fun i j => Disjoint (dyadicRoundCoordinates i) (dyadicRoundCoordinates j)) := by
  have hOrdered (i j : ℕ) (hij : i < j) : Disjoint (dyadicRoundCoordinates i) (dyadicRoundCoordinates j) := by
    have hPow : (2 : ℕ)^(i+2) ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    apply Finset.disjoint_left.mpr
    intro x hxI hxJ
    have hI := mem_Ico.mp hxI
    have hJ := mem_Ico.mp hxJ
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hOrdered i j h
  · exact (hOrdered j i h).symm

theorem dyadic_round_coordinates_interval (i : ℕ) :
    dyadicRoundCoordinates i = Finset.Ico (2*2^i) (3*2^i+2^i) := by
  unfold dyadicRoundCoordinates
  have hStart : (2 : ℕ)^(i+1) = 2*2^i := by rw [pow_succ]; ring
  have hEnd : (2 : ℕ)^(i+2) = 3*2^i+2^i := by rw [pow_add]; ring
  rw [hStart,hEnd]

end KacSecondMomentLimitSet
