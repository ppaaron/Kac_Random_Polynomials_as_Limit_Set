import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def extendedThreshold {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1))
    (s : Bool × ℕ) : ℕ := by
  classical
  exact if hs : s ∈ S then (w ⟨s, hs⟩).val else 0

noncomputable def positiveThresholdHeight {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1))
    (s : Bool × ℕ) : ℕ := max 1 (extendedThreshold S w s)

noncomputable def activeThresholdRows {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)) : Finset (Bool × ℕ) := by
  classical
  exact S.filter (fun s => 0 < extendedThreshold S w s)

theorem extendedThreshold_on_subtype {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)) (s : S) :
    extendedThreshold S w s = (w s).val := by
  classical
  simp only [extendedThreshold, dif_pos s.property]

theorem positiveThresholdHeight_positive {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)) :
    ∀ s, 1 ≤ positiveThresholdHeight S w s := fun _ => le_max_left _ _

theorem activeThresholdRows_subset {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)) :
    activeThresholdRows S w ⊆ S := Finset.filter_subset _ _

theorem positiveThresholdHeight_on_active {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1))
    {s : Bool × ℕ} (hs : s ∈ activeThresholdRows S w) :
    positiveThresholdHeight S w s = extendedThreshold S w s := by
  have hPos := (Finset.mem_filter.mp hs).2
  exact max_eq_right (by omega)

theorem positiveThresholdHeight_active_le_cap {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1))
    {s : Bool × ℕ} (hs : s ∈ activeThresholdRows S w) : positiveThresholdHeight S w s ≤ C := by
  have hsS := (Finset.mem_filter.mp hs).1
  rw [positiveThresholdHeight_on_active S w hs]
  have hEq := extendedThreshold_on_subtype S w (⟨s, hsS⟩ : S)
  change extendedThreshold S w s = _ at hEq
  rw [hEq]
  exact Nat.le_of_lt_succ (w ⟨s, hsS⟩).isLt

theorem sum_positiveThresholdHeight_active {C : ℕ} (S : Finset (Bool × ℕ)) (w : S → Fin (C + 1)) :
    (∑ s ∈ activeThresholdRows S w, (positiveThresholdHeight S w s : ℝ)) = ∑ s : S, ((w s).val : ℝ) := by
  classical
  have hSum : (∑ s ∈ activeThresholdRows S w, (positiveThresholdHeight S w s : ℝ)) =
      ∑ s ∈ S, (extendedThreshold S w s : ℝ) := by
    rw [activeThresholdRows, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hp : 0 < extendedThreshold S w s
    · rw [if_pos hp]
      have hEq : positiveThresholdHeight S w s = extendedThreshold S w s := max_eq_right (by omega)
      rw [hEq]
    · have hz : extendedThreshold S w s = 0 := by omega
      rw [if_neg hp, hz]
      norm_num
  rw [hSum, ← Finset.sum_coe_sort S (fun s : Bool × ℕ => (extendedThreshold S w s : ℝ))]
  apply Finset.sum_congr rfl
  intro s _
  rw [extendedThreshold_on_subtype]

theorem positiveThresholdHeight_active_ge_baseline {C : ℕ} (S : Finset (Bool × ℕ))
    (w : S → Fin (C + 1)) (b : Bool × ℕ → ℕ)
    (hW : ∀ s : S, w s = 0 ∨ b s ≤ (w s).val)
    {s : Bool × ℕ} (hs : s ∈ activeThresholdRows S w) : b s ≤ positiveThresholdHeight S w s := by
  have hsS := (Finset.mem_filter.mp hs).1
  have hPos := (Finset.mem_filter.mp hs).2
  have hEq := extendedThreshold_on_subtype S w (⟨s, hsS⟩ : S)
  change extendedThreshold S w s = _ at hEq
  rcases hW ⟨s, hsS⟩ with hZero | hBig
  · rw [hEq, hZero, Fin.val_zero] at hPos
    omega
  · rw [positiveThresholdHeight_on_active S w hs, hEq]
    exact hBig

end KacFiniteMomentLimitSet
