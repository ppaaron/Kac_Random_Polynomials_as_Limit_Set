import KacChapterSeven.GapWindowComparison
import KacChapterSeven.EndTail
import KacSecondMomentLimitSet.UnitTanhAnnuli

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def windowAnnuli (a : ℝ) := unitTanhAnnuli a ∪ unitTanhAnnuli (a+1)
def windowZone (a : ℝ) := Icc (Real.tanh (unclock a)) (Real.tanh (unclock (a+1)))

theorem window_annuli_count (a : ℝ) : (windowAnnuli a).card ≤ 32 :=
  (Finset.card_union_le _ _).trans (by rw [unitTanhAnnuli_card,unitTanhAnnuli_card])

theorem window_annuli_cover {a : ℝ} (ha : 2 ≤ a) :
    windowZone a ⊆ ⋃ r ∈ windowAnnuli a, annulusZone r := by
  obtain ⟨⟨hl,_⟩,_⟩ := unclock_spec (show 0 ≤ a by linarith)
  obtain ⟨⟨_,hu⟩,_⟩ := unclock_spec (show 0 ≤ a+1 by linarith)
  rintro x ⟨hx,hx'⟩
  by_cases hh : x ≤ Real.tanh (a+1)
  · obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (unit_tanh_interval_subset_annuli ha
      ⟨(real_tanh_strictMono.monotone hl).trans hx,hh⟩)
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_union_left _ hk,h⟩
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (unit_tanh_interval_subset_annuli
    (show 2 ≤ a+1 by linarith) ⟨(lt_of_not_ge hh).le,hx'.trans (real_tanh_strictMono.monotone hu)⟩)
  exact mem_iUnion₂.mpr ⟨k,Finset.mem_union_right _ hk,h⟩

theorem window_annuli_scale {a : ℝ} {k : ℕ} (ha : 2 ≤ a) (hk : k ∈ windowAnnuli a) :
    Real.exp (2*a-5) ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 32768*Real.exp (2*a) := by
  rcases Finset.mem_union.mp hk with h|h
  · obtain ⟨hl,hu⟩ := unit_tanh_annuli_scale_bounds ha h
    exact ⟨hl,hu.trans (by gcongr; linarith)⟩
  obtain ⟨hl,hu⟩ := unit_tanh_annuli_scale_bounds (show 2 ≤ a+1 by linarith) h
  exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans hl,hu.trans (by gcongr; linarith)⟩

theorem InsideGap.bounds {L H : ℝ} {n k j : ℕ} (hL : 30 ≤ L) (h : InsideGap L H n k j) :
    H-2 ≤ 2*cellStart L k j ∧ 2*cellStart L k j + H ≤ Real.log n := by
  let a := cellStart L k j
  have ha : 0 ≤ a := by
    unfold a cellStart
    linarith [gap_start_large hL k,Nat.cast_nonneg (α:=ℝ) j]
  have hu := (clockWindow_bounds ha).1
  have hx := h (unclock a) (left_mem_Icc.mpr (by linarith))
  have he : 2*unclock a + H ≤ Real.log n := hx.2.trans (min_le_right _ _)
  obtain ⟨hl,hr⟩ := (unclock_spec ha).1
  change _ ≤ 2*a ∧ 2*a+_ ≤ _
  constructor <;> linarith [gapStart_pos hL k,hx.1]

end KacChapterSeven
