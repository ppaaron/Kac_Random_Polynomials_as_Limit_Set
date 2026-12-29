import KacFiniteMomentLimitSet.RootSeparatedCells
import KacFiniteMomentLimitSet.LatticeNodeGroups

set_option autoImplicit false

open Set

namespace KacFiniteMomentLimitSet

theorem exists_root_separated_lattice_node_groups
    (E : Finset ℕ) (d base ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ v : Fin ℓ × Fin d → ℕ, Function.Injective v ∧
      (∀ p, base ≤ v p ∧ v p < base + ℓ * (d + 4 * E.card)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ r : Fin ℓ, ∀ i j : Fin d,
        (t * (ℓ : ℝ)) * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v (r, i) : ℝ) - t * (v (r, j) : ℝ)|) ∧
      ∀ p, ∀ j ∈ E, (ℓ : ℝ) ≤ |(v p : ℝ) - (j : ℝ)| := by
  have hℓReal : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  obtain ⟨f, hf, hF⟩ := exists_ordered_root_separated_cells E d (base : ℝ) hℓReal
  let v := latticeNodeGroups (ℓ := ℓ) f base
  refine ⟨v, latticeNodeGroups_injective hℓ f hf.injective base,
    latticeNodeGroups_bounds f (fun i => (hF i).1) base, ?_, ?_⟩
  · intro t ht r i j
    exact latticeNodeGroups_real_separation f hf base ht r i j
  · intro p j hj
    have hX : (v p : ℝ) ∈ Icc (realIntervalCellLeft (base : ℝ) (ℓ : ℝ) (f p.2))
        (realIntervalCellLeft (base : ℝ) (ℓ : ℝ) (f p.2) + (ℓ : ℝ)) := by
      have hEq : (v p : ℝ) = (base : ℝ) + (ℓ : ℝ) * (f p.2 : ℝ) + (p.1.val : ℝ) := by
        simp only [v, latticeNodeGroups, Nat.cast_add, Nat.cast_mul]
        ring
      have hOffset : (p.1.val : ℝ) < (ℓ : ℝ) := Nat.cast_lt.mpr p.1.isLt
      rw [hEq]
      dsimp only [realIntervalCellLeft]
      exact ⟨by linarith only [Nat.cast_nonneg (α := ℝ) p.1.val], by linarith only [hOffset]⟩
    exact (hF p.2).2 (v p : ℝ) hX j hj

end KacFiniteMomentLimitSet
