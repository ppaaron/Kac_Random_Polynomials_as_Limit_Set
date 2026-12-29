import KacChapterSeven.GapClock

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem gapClock_cont : Continuous gapClock :=
  continuous_iff_continuousAt.mpr fun u => (gapClock_derivative u).continuousAt

theorem gapClock_surj {a : ℝ} (ha : 0 ≤ a) :
    ∃ u ∈ Icc a (a+1), gapClock u = a :=
  intermediate_value_Icc (by linarith : a ≤ a+1) gapClock_cont.continuousOn
    ⟨(gapClock_bounds ha).2, by linarith [(gapClock_bounds (by linarith : 0 ≤ a+1)).1]⟩

def unclock (a : ℝ) := if h : 0 ≤ a then (gapClock_surj h).choose else 0

theorem unclock_spec {a : ℝ} (ha : 0 ≤ a) :
    unclock a ∈ Icc a (a+1) ∧ gapClock (unclock a) = a := by
  rw [unclock,dif_pos ha]
  exact (gapClock_surj ha).choose_spec

def clockWindow (a : ℝ) := Icc (unclock a) (unclock (a+1))

theorem clockWindow_bounds {a : ℝ} (ha : 0 ≤ a) :
    unclock a+1 ≤ unclock (a+1) ∧ clockWindow a ⊆ Icc a (a+2) := by
  obtain ⟨⟨hl,hr⟩,hl'⟩ := unclock_spec ha
  obtain ⟨⟨hm,hn⟩,hr'⟩ := unclock_spec (show 0 ≤ a+1 by linarith)
  have h : unclock a < unclock (a+1) := lt_of_le_of_ne (hr.trans hm) (by
    intro he; rw [he] at hl'; linarith)
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope gapClock (fun u => Real.tanh (2*u)) h
    gapClock_cont.continuousOn (fun t _ => gapClock_derivative t)
  rw [hr',hl',eq_div_iff (sub_ne_zero.mpr h.ne')] at hu
  have hs := mul_le_of_le_one_left (sub_nonneg.mpr h.le) (Real.tanh_lt_one (2*u)).le
  exact ⟨by linarith,Icc_subset_Icc hl (by linarith)⟩

theorem clockWindow_iff {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    u ∈ clockWindow a ↔ gapClock u ∈ Icc a (a+1) := by
  obtain ⟨⟨hl,_⟩,hl'⟩ := unclock_spec ha
  obtain ⟨⟨hm,_⟩,hr'⟩ := unclock_spec (show 0 ≤ a+1 by linarith)
  have h₁ := gapClock_strict.le_iff_le (show unclock a ∈ Ici 0 from ha.trans hl) (mem_Ici.mpr hu)
  have h₂ := gapClock_strict.le_iff_le (mem_Ici.mpr hu)
    (show unclock (a+1) ∈ Ici 0 from (show 0 ≤ a+1 by linarith).trans hm)
  rw [hl'] at h₁
  rw [hr'] at h₂
  exact (and_congr h₁ h₂).symm

theorem clockWindow_image {a : ℝ} (ha : 0 ≤ a) {u : ℝ} (hu : u ∈ clockWindow a) :
    gapClock u ∈ Icc a (a+1) :=
  (clockWindow_iff ha (ha.trans ((clockWindow_bounds ha).2 hu).1)).mp hu

end KacChapterSeven
