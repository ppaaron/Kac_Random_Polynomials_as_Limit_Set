import KacFiniteMomentLimitSet.FiniteMomentAnnulusCountTail

set_option autoImplicit false

open MeasureTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem measureReal_signed_annulus_tail_le_microcells
    {P : Measure (ℕ → ℝ)} [IsFiniteMeasure P]
    (S : Finset (Bool × ℕ)) (α : Bool → ℕ → ℝ) (n : ℕ) (G : Set (ℕ → ℝ)) (v a : ℝ)
    (hTail : ∀ j : Fin 1024, P.real (G ∩ {ξ | v / 1024 ≤ ∑ s ∈ S,
      (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ)}) ≤ a) :
    P.real (G ∩ {ξ | v ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}) ≤ 1024 * a := by
  let E (j : Fin 1024) := G ∩ {ξ | v / 1024 ≤ ∑ s ∈ S,
    (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ)}
  have hSub : G ∩ {ξ | v ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ⊆ ⋃ j, E j := by
    intro ξ hξ
    have hNat := sum_log_annulus_roots_le_microcell_sums S ξ α n
    have hRoots : (∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)) ≤
        ∑ j : Fin 1024, ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ) := by
      dsimp only [dyadicShallowAnnulusCount]
      exact_mod_cast hNat
    have hSum : (∑ _j : Fin 1024, v / 1024) ≤
        ∑ j : Fin 1024, ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        show (1024 : ℝ) * (v / 1024) = v by ring] using hξ.2.trans hRoots
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty : (Finset.univ : Finset (Fin 1024)).Nonempty) hSum
    exact Set.mem_iUnion.mpr ⟨j, hξ.1, hj⟩
  exact (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun j _ => hTail j)).trans_eq (by simp)))

end KacFiniteMomentLimitSet
