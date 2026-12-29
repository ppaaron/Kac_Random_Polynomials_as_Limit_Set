import KacChapterSeven.RowGrid

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

open scoped Classical in
def FilterLoss (n H : ℕ) (B κ : ℝ) :=
  ∀ y : ℝ, 0 < y → ∀ c : Path, (∀ i, 0 ≤ c i) →
    ∑ i ∈ Finset.range (n+1), c i ≤ B*Real.log n →
    ∀ (S : Finset RowIndex) (C : ℕ) (w : S → Fin (C+1)),
      (∀ s, w s = 0 ∨ H ≤ (w s).val) →
      (∑ s ∈ Finset.univ.filter (fun s : S =>
        ¬filterAffordable (rowFilter n c (gridTime y s.val) (w s).val) (w s).val),
        ((w s).val:ℝ)) ≤ κ/2*Real.log n

theorem filter_loss {B κ : ℝ} (hb : 0 < B) (hk : 0 < κ) :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, 3 ≤ n → FilterLoss n H B κ := by
  classical
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_inadmissible_microcell_filter_budget
      (by norm_num [removalFraction] : 0 < removalFraction) hb.le (half_pos hk))] with H h
  intro n hn y hy c hc he S C w hw
  let F := activeThresholdRows S w
  let v := fun s => (positiveThresholdHeight S w s:ℝ)
  have hu (s : RowIndex) (hs : s ∈ F) : (H:ℝ) ≤ v s :=
    Nat.cast_le.mpr (positiveThresholdHeight_active_ge_baseline S w (fun _ => H) hw hs)
  have h' := h.2 y (Real.log n) hy (zero_le_one.trans (row_depth hn).1)
    (Finset.range (n+1)) c F v (fun i _ => hc i) hu he
  rw [sum_bad_thresholds_eq_active S w
    (fun s k => filterAffordable (rowFilter n c (gridTime y s) k) k)]
  simpa only [filterAffordable,rowFilter,gridTime,not_le] using h'

end KacChapterSeven
