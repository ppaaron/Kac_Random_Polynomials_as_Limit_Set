import KacSecondMomentLimitSet.FiniteMonotoneGaps

set_option autoImplicit false

open Set

namespace KacSecondMomentLimitSet

theorem congruent_index_cast_gap {m : ℕ} (v : Fin m → ℕ) (hv : StrictMono v)
    (hMod : ∀ i j, v i % 64 = v j % 64) (i j : Fin m) (hij : i ≤ j) :
    64 * ((j.val : ℝ) - (i.val : ℝ)) ≤ (v j : ℝ) - (v i : ℝ) := by
  have hQuotient : StrictMono (fun k => v k / 64) := by
    intro a b hab
    have hOrder := hv hab
    have hSame := hMod a b
    change v a / 64 < v b / 64
    omega
  have hRank := fin_strictMono_nat_cast_gap (fun k => v k / 64) hQuotient i j hij
  have hi := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (v i) 64)
  have hj := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (v j) 64)
  have hModReal := congrArg (fun k : ℕ => (k : ℝ)) (hMod i j)
  push_cast at hi hj
  nlinarith only [hRank, hi, hj, hModReal]

theorem congruent_unit_cells_separated {m L : ℕ} (v : Fin m → ℕ) (hv : StrictMono v)
    (hMod : ∀ i j, v i % 64 = v j % 64) (a : ℝ) (u : Fin m → Fin L → ℝ)
    (hWithin : ∀ i b, u i b ∈ Icc (a + (v i : ℝ)) (a + (v i : ℝ) + 1)) :
    ∀ i j b c, 32 * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i b - u j c| := by
  have hForward (i j : Fin m) (hij : i < j) (b c : Fin L) :
      32 * ((j.val : ℝ) - (i.val : ℝ)) ≤ u j c - u i b := by
    have hGap := congruent_index_cast_gap v hv hMod i j hij.le
    have hRank : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hi := hWithin i b
    have hj := hWithin j c
    linarith only [hGap, hRank, hi.2, hj.1]
  intro i j b c
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hReal : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij.le
    rw [abs_of_nonpos (sub_nonpos.mpr hReal)]
    have hAbs := le_abs_self (u j c - u i b)
    rw [abs_sub_comm] at hAbs
    have hh := hForward i j hij b c
    linarith only [hh, hAbs]
  · simp only [sub_self, abs_zero, mul_zero]
    exact abs_nonneg _
  · have hReal : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hji.le
    rw [abs_of_nonneg (sub_nonneg.mpr hReal)]
    exact (hForward j i hji c b).trans (le_abs_self _)

end KacSecondMomentLimitSet
