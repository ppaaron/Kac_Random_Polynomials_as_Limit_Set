import KacFiniteMomentLimitSet.ShallowLogRootCount
import KacLimitSet2611.KacOriginBandRootCover

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def shallowMicrocellFactor (j : Fin 1024) : ℝ := 1 + (j.val : ℝ) / 1024

noncomputable def shallowMicrocellScale (m : ℝ) (j : Fin 1024) : ℝ := shallowMicrocellFactor j / m

theorem shallowMicrocellFactor_bounds (j : Fin 1024) : 1 ≤ shallowMicrocellFactor j ∧ shallowMicrocellFactor j ≤ 2 := by
  have hj : (j.val : ℝ) < 1024 := by exact_mod_cast j.isLt
  dsimp only [shallowMicrocellFactor]
  constructor <;> nlinarith only [hj, Nat.cast_nonneg (α := ℝ) j.val]

theorem shallowMicrocellScale_positive {m : ℝ} (hm : 0 < m) (j : Fin 1024) :
    0 < shallowMicrocellScale m j := div_pos (zero_lt_one.trans_le (shallowMicrocellFactor_bounds j).1) hm

set_option maxHeartbeats 1400000 in
theorem exists_shallow_microcell_cover {m x : ℝ} (hm : 0 < m) (hx : x ∈ Icc (1 / m) (2 / m)) :
    ∃ j : Fin 1024, x ∈ Icc (shallowMicrocellScale m j)
      (shallowMicrocellScale m j + shallowMicrocellScale m j / 1024) := by
  let d := 1024 * (m * x - 1)
  have hLo := (div_le_iff₀ hm).mp hx.1
  have hHi := (le_div_iff₀ hm).mp hx.2
  have hd : 0 ≤ d := by dsimp only [d]; nlinarith only [hLo]
  have hdHi : d ≤ 1024 := by dsimp only [d]; nlinarith only [hHi]
  let k := ⌊d⌋₊
  let j : Fin 1024 := ⟨min k 1023, by omega⟩
  have hjLo : (j.val : ℝ) ≤ d := (Nat.cast_le.mpr (min_le_left k 1023)).trans (Nat.floor_le hd)
  have hjHi : d ≤ (j.val : ℝ) + 1 := by
    by_cases hk : k ≤ 1023
    · change d ≤ ((min k 1023 : ℕ) : ℝ) + 1
      rw [min_eq_left hk]
      exact (Nat.lt_floor_add_one d).le
    · have hk' : 1023 ≤ k := by omega
      change d ≤ ((min k 1023 : ℕ) : ℝ) + 1
      rw [min_eq_right hk']
      norm_num
      exact hdHi
  have hLeft : shallowMicrocellScale m j ≤ x := by
    apply (div_le_iff₀ hm).mpr
    dsimp only [shallowMicrocellFactor]
    dsimp only [d] at hjLo
    nlinarith only [hjLo]
  have hRight : x ≤ shallowMicrocellScale m j + shallowMicrocellScale m j / 1024 := by
    have hEval : shallowMicrocellScale m j + shallowMicrocellScale m j / 1024 =
        (shallowMicrocellFactor j + shallowMicrocellFactor j / 1024) / m := by
      dsimp only [shallowMicrocellScale]
      ring
    rw [hEval]
    apply (le_div_iff₀ hm).mpr
    dsimp only [d] at hjHi
    dsimp only [shallowMicrocellFactor]
    nlinarith only [hjHi, Nat.cast_nonneg (α := ℝ) j.val]
  exact ⟨j, hLeft, hRight⟩

theorem shallow_log_annulus_subset_microcells {m : ℝ} (hm : 0 < m) :
    (fun u : ℝ => Real.exp (-u)) '' Icc (1 / m) (2 / m) ⊆
      ⋃ j : Fin 1024, shallowLogCell (shallowMicrocellScale m j) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨j, hj⟩ := exists_shallow_microcell_cover hm hx
  exact Set.mem_iUnion.mpr ⟨j, ⟨x, hj, rfl⟩⟩

end KacFiniteMomentLimitSet
