import KacFiniteMomentLimitSet.ShallowMicrocellCover

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem realRootCount_log_annulus_le_microcell_sum
    (ξ : ℕ → ℝ) (n : ℕ) {m : ℝ} (hm : 0 < m) :
    realRootCount (kacPolynomial ξ n) ((fun u : ℝ => Real.exp (-u)) '' Icc (1 / m) (2 / m)) ≤
      ∑ j : Fin 1024, shallowLogRootCount ξ n (shallowMicrocellScale m j) := by
  have hUnion := realRootCount_union_finset_le_sum (kacPolynomial ξ n)
    (Finset.univ : Finset (Fin 1024)) (fun j => shallowLogCell (shallowMicrocellScale m j))
  simp only [Finset.mem_univ, Set.iUnion_true] at hUnion
  exact (realRootCount_mono _ (shallow_log_annulus_subset_microcells hm)).trans hUnion

theorem sum_log_annulus_roots_le_microcell_sums
    (S : Finset (Bool × ℕ)) (ξ : ℕ → ℝ) (α : Bool → ℕ → ℝ) (n : ℕ) :
    (∑ s ∈ S, realRootCount (kacPolynomial (fun i => α s.1 i * ξ i) n)
      ((fun u : ℝ => Real.exp (-u)) '' Icc (1 / (2 : ℝ) ^ s.2) (2 / (2 : ℝ) ^ s.2))) ≤
      ∑ j : Fin 1024, ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n
        (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  exact realRootCount_log_annulus_le_microcell_sum (fun i => α s.1 i * ξ i) n (by positivity)

end KacFiniteMomentLimitSet
