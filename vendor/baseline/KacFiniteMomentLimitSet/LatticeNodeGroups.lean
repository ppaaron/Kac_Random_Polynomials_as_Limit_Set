import KacFiniteMomentLimitSet.SkippedCellSelection

set_option autoImplicit false

namespace KacFiniteMomentLimitSet

def latticeNodeGroups {d ℓ : ℕ} (f : Fin d → ℕ) (base : ℕ) (p : Fin ℓ × Fin d) : ℕ :=
  base + (ℓ * f p.2 + p.1.val)

theorem latticeNodeGroups_injective {d ℓ : ℕ} (hℓ : 0 < ℓ) (f : Fin d → ℕ)
    (hf : Function.Injective f) (base : ℕ) : Function.Injective (latticeNodeGroups (ℓ := ℓ) f base) := by
  intro p q hEq
  have hSum : ℓ * f p.2 + p.1.val = ℓ * f q.2 + q.1.val := Nat.add_left_cancel hEq
  have hMod := congrArg (fun n : ℕ => n % ℓ) hSum
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, zero_add,
    Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt] at hMod
  have hFirst : p.1 = q.1 := Fin.ext hMod
  have hMultiply : ℓ * f p.2 = ℓ * f q.2 := by omega
  have hSecond : p.2 = q.2 := hf (Nat.eq_of_mul_eq_mul_left hℓ hMultiply)
  exact Prod.ext hFirst hSecond

theorem latticeNodeGroups_bounds {d ℓ N : ℕ} (f : Fin d → ℕ) (hF : ∀ j, f j < N)
    (base : ℕ) (p : Fin ℓ × Fin d) :
    base ≤ latticeNodeGroups f base p ∧ latticeNodeGroups f base p < base + ℓ * N := by
  have hStep := Nat.mul_le_mul_left ℓ (Nat.succ_le_of_lt (hF p.2))
  have hOffset := p.1.isLt
  dsimp only [latticeNodeGroups]
  constructor
  · omega
  · nlinarith only [hStep, hOffset]

theorem latticeNodeGroups_real_separation {d ℓ : ℕ} (f : Fin d → ℕ) (hf : StrictMono f)
    (base : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : Fin ℓ) (i j : Fin d) :
    (t * (ℓ : ℝ)) * |(i.val : ℝ) - (j.val : ℝ)| ≤
      |t * (latticeNodeGroups f base (r, i) : ℝ) - t * (latticeNodeGroups f base (r, j) : ℝ)| := by
  have hEq : t * (latticeNodeGroups f base (r, i) : ℝ) - t * (latticeNodeGroups f base (r, j) : ℝ) =
      (t * (ℓ : ℝ)) * ((f i : ℝ) - (f j : ℝ)) := by
    simp only [latticeNodeGroups, Nat.cast_add, Nat.cast_mul]
    ring
  rw [hEq, abs_mul, abs_of_nonneg (mul_nonneg ht (Nat.cast_nonneg ℓ))]
  exact mul_le_mul_of_nonneg_left (strictMono_fin_nat_real_separation f hf i j) (mul_nonneg ht (Nat.cast_nonneg ℓ))

end KacFiniteMomentLimitSet
