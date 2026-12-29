import KacFiniteMomentLimitSet.RootSeparatedNodeGroups
import KacFiniteMomentLimitSet.HoleFreeNodeGroups

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

theorem exists_root_and_hole_free_node_groups
    (E J : Finset ℕ) (d base ℓ : ℕ) (hSize : 2 * J.card + 8 ≤ ℓ) :
    ∃ m : ℕ, 0 < m ∧ 2 ∣ m ∧ 2 * m ≤ ℓ ∧ ℓ ≤ 4 * m ∧
      ∃ v : Fin (2 * m) × Fin d → ℕ, Function.Injective v ∧
        (∀ p, base ≤ v p ∧ v p < base + ℓ * (d + 4 * E.card)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ r : Fin (2 * m), ∀ i j : Fin d,
          (t * (ℓ : ℝ)) * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v (r, i) : ℝ) - t * (v (r, j) : ℝ)|) ∧
        (∀ p, ∀ j ∈ E, (ℓ : ℝ) ≤ |(v p : ℝ) - (j : ℝ)|) ∧
        ∀ p, v p ∉ J := by
  have hℓ : 0 < ℓ := by omega
  obtain ⟨v, hv, hBound, hSep, hDist⟩ := exists_root_separated_lattice_node_groups E d base ℓ hℓ
  obtain ⟨R, hDiv, hRLe, hRLower, f, hf, hFree⟩ := retain_multiple_four_groups v hv J (by omega)
  have hRDouble : 2 * (R / 2) = R := by
    obtain ⟨k, hk⟩ := hDiv
    omega
  have hEven : 2 ∣ R / 2 := by
    obtain ⟨k, hk⟩ := hDiv
    refine ⟨k, ?_⟩
    omega
  let m := R / 2
  let e : Fin (2 * m) → Fin R := Fin.cast hRDouble
  let w (p : Fin (2 * m) × Fin d) := v (f (e p.1), p.2)
  have hm : 0 < m := by dsimp only [m]; omega
  refine ⟨m, hm, hEven, by dsimp only [m]; omega, by dsimp only [m]; omega, w, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hEq
    have hpq := hv hEq
    have hFirst : p.1 = q.1 := Fin.cast_injective _ (hf (congrArg Prod.fst hpq))
    have hSecond : p.2 = q.2 := congrArg (fun z : Fin ℓ × Fin d => z.2) hpq
    exact Prod.ext hFirst hSecond
  · intro p
    exact hBound (f (e p.1), p.2)
  · intro t ht r i j
    exact hSep t ht (f (e r)) i j
  · intro p j hj
    exact hDist (f (e p.1), p.2) j hj
  · intro p
    exact hFree (e p.1) p.2

end KacFiniteMomentLimitSet
