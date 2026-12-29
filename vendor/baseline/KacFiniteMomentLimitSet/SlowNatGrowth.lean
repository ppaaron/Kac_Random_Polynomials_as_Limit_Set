import Mathlib

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def thresholdCandidates (B : ℕ → ℝ) (T : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊T⌋₊ + 1)).filter (fun j => B j ≤ T)

noncomputable def slowThresholdIndex (B : ℕ → ℝ) (T : ℝ) : ℕ :=
  max 1 ((thresholdCandidates B T).sup id)

theorem slowThresholdIndex_one_le (B : ℕ → ℝ) (T : ℝ) : 1 ≤ slowThresholdIndex B T := le_max_left _ _

theorem slowThresholdIndex_monotone (B : ℕ → ℝ) : Monotone (slowThresholdIndex B) := by
  intro T U hTU
  have hSub : thresholdCandidates B T ⊆ thresholdCandidates B U := by
    intro j hj
    obtain ⟨hjRange, hjB⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hjRange).trans_le (Nat.add_le_add_right (Nat.floor_le_floor hTU) 1)), hjB.trans hTU⟩
  exact max_le_max le_rfl (Finset.sup_mono hSub)

theorem tendsto_slowThresholdIndex (B : ℕ → ℝ) : Tendsto (slowThresholdIndex B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (j : ℝ), eventually_ge_atTop (B j)] with T hT hB
  have hMem : j ∈ thresholdCandidates B T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hT)), hB⟩
  exact (Finset.le_sup (f := id) hMem).trans (le_max_right _ _)

theorem eventually_slowThresholdIndex_threshold (B : ℕ → ℝ) :
    ∀ᶠ T : ℝ in atTop, B (slowThresholdIndex B T) ≤ T := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (B 1)] with T hT hB
  have hMem : 1 ∈ thresholdCandidates B T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by exact_mod_cast hT))), hB⟩
  have hNonempty : (thresholdCandidates B T).Nonempty := ⟨1, hMem⟩
  have hSup : 1 ≤ (thresholdCandidates B T).sup id := Finset.le_sup (f := id) hMem
  have hEq : slowThresholdIndex B T = (thresholdCandidates B T).sup id := max_eq_right hSup
  have hSupMem : (thresholdCandidates B T).sup id ∈ thresholdCandidates B T := by
    have h := (thresholdCandidates B T).sup_mem_of_nonempty (f := id) hNonempty
    simpa only [Set.image_id] using h
  rw [hEq]
  exact (Finset.mem_filter.mp hSupMem).2

theorem exists_slow_nat_growth (P : ℕ → ℝ → Prop) (hP : ∀ j, ∀ᶠ T : ℝ in atTop, P j T)
    {α : ℝ} (hα : 0 < α) :
    ∃ q : ℝ → ℕ, Monotone q ∧ (∀ T, 1 ≤ q T) ∧ Tendsto q atTop atTop ∧
      ∀ᶠ T : ℝ in atTop, (q T : ℝ) ≤ T ^ α ∧ ∀ j ≤ q T, P j T := by
  classical
  have hAll (n : ℕ) : ∀ᶠ T : ℝ in atTop, (n : ℝ) ≤ T ^ α ∧ ∀ j ≤ n, P j T := by
    have hFinite := (Filter.eventually_all_finset (Finset.range (n + 1))).mpr (fun j _ => hP j)
    filter_upwards [hFinite, (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (n : ℝ))]
      with T hFinite hPower
    exact ⟨hPower, fun j hj => hFinite j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  have hThreshold (n : ℕ) : ∃ B : ℝ, ∀ T : ℝ, B ≤ T → (n : ℝ) ≤ T ^ α ∧ ∀ j ≤ n, P j T :=
    Filter.eventually_atTop.mp (hAll n)
  choose B hB using hThreshold
  refine ⟨slowThresholdIndex B, slowThresholdIndex_monotone B, slowThresholdIndex_one_le B,
    tendsto_slowThresholdIndex B, ?_⟩
  filter_upwards [eventually_slowThresholdIndex_threshold B] with T hT
  exact hB (slowThresholdIndex B T) T hT

end KacFiniteMomentLimitSet
