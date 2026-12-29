import KacChapterSeven.MarkCollision

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def hitWindow (a : ℝ) := {w : MarkPath | ∃ j, w ∈ firstHit j ∧
    a/10000 ≤ (j:ℝ)+1 ∧ (j:ℝ)+1 ≤ 10000*a}

theorem hitWindow_meas (a : ℝ) : MeasurableSet (hitWindow a) := by
  unfold hitWindow
  simp only [setOf_exists,setOf_and]
  exact MeasurableSet.iUnion fun _ =>
    (firstHit_meas _).inter ((MeasurableSet.const _).inter (MeasurableSet.const _))

theorem hitWindow_prob {a : ℝ} (ha : 2 ≤ a) : (markColumn a).real (hitWindow a)ᶜ ≤ 0.0002 := by
  letI := column_prob ha
  have hv : 0 < a := by linarith
  let M := markColumn a
  let E := fun j : ℕ => firstHit j ∩ {_w : MarkPath | 10000*a < (j:ℝ)+1}
  let F := {w : MarkPath | ∃ j, w ∈ firstHit j ∧ (j:ℝ)+1 < a/10000}
  have hE : M.real (⋃ j, E j) ≤ 0.0001 := by
    have h := (hit_averages ha).2.div_const (10000*a)
    rw [show a/(10000*a) = 0.0001 by norm_num; field_simp] at h
    apply real_union_of_series _ h
    intro j
    by_cases hj : 10000*a < (j:ℝ)+1
    · apply (measureReal_mono (show E j ⊆ firstHit j from inter_subset_left)
        (measure_ne_top M _)).trans
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hj.le measureReal_nonneg
    · have hh : E j = ∅ := eq_empty_of_forall_notMem (fun _ hw => hj hw.2)
      rw [hh,measureReal_empty]
      exact div_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (by positivity)
  have hF : M.real F ≤ 0.0001 := by
    by_cases hh : 1 ≤ a/10000
    · have hs : F ⊆ hitBy (a/10000-1) := by
        rintro w ⟨j,hj,h⟩
        exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_floor (by linarith only [h]))),hj⟩
      apply (measureReal_mono hs (measure_ne_top M _)).trans
      apply (hitBy_prob ha (sub_nonneg.mpr hh)).trans
      rw [sub_add_cancel,div_le_iff₀ hv]
      linarith
    · have he : F = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro w ⟨j,_,h⟩
        linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [he,measureReal_empty]; norm_num
  have hs : ∀ᵐ w ∂M, w ∈ (hitWindow a)ᶜ → w ∈ (F ∪ (⋃ j, E j)) := by
    filter_upwards [hit_ae ha] with w hw
    obtain ⟨j,hj⟩ := hw
    intro hn
    rcases lt_or_ge ((j:ℝ)+1) (a/10000) with h|h
    · exact Or.inl ⟨j,hj,h⟩
    · exact Or.inr (mem_iUnion.mpr ⟨j,hj,lt_of_not_ge fun h' => hn ⟨j,hj,h,h'⟩⟩)
  apply (ENNReal.toReal_mono (measure_ne_top M _) (measure_mono_ae hs)).trans
  exact (measureReal_union_le _ _).trans ((add_le_add hF hE).trans (by norm_num))

def clusterCrowded (i : ℕ) :=
  ⋃ l : ℕ, crowded i (i+(l+1)) (collisionFactor l) ∩
    {_w : MarkColumns | i+(l+1) ∈ block (clusterIndex i)}

def positionGood (m : Path) (i : ℕ) :=
  ((fun w : MarkColumns => w i) ⁻¹' hitWindow (m i)) ∩ (clusterCrowded i)ᶜ

theorem positionGood_prob {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) : (columns m).real (positionGood m i)ᶜ ≤ 0.0352 := by
  have hm := all_scales hp (by linarith)
  letI := columns_prob hm
  have hsub : clusterCrowded i ⊆ collision i := by
    intro w hw
    obtain ⟨l,hl⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨l,hl.1⟩
  have h := (measureReal_mono hsub (measure_ne_top (columns m) _)).trans
    (collision_probability hp hL i).le
  rw [positionGood,compl_inter,compl_compl,← preimage_compl]
  apply (measureReal_union_le _ _).trans
  rw [(column_map hm i).measureReal_preimage (hitWindow_meas _).compl.nullMeasurableSet]
  exact (add_le_add (hitWindow_prob (hm i)) h).trans (by norm_num)

end KacChapterSeven
