import KacChapterSeven.MarkOrder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def afterMark (s : ℕ) (w : MarkPath) : MarkPath := fun i => w (s+i)

theorem afterMark_meas (s : ℕ) : Measurable (afterMark s) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem mark_independent {a : ℝ} (ha : 2 ≤ a) :
    iIndepFun (fun i (w : MarkPath) => w i) (markColumn a) := by
  letI := mark_prob ha
  exact iIndepFun_infinitePi (P := fun _ : ℕ => markLaw a) (X := fun _ => id)
    (fun _ => measurable_id)

theorem afterMark_law {a : ℝ} (ha : 2 ≤ a) (s : ℕ) :
    MeasurePreserving (afterMark s) (markColumn a) (markColumn a) := by
  have he (i : ℕ) : MeasurePreserving (fun w : MarkPath => w i) (markColumn a) (markLaw a) :=
    marks_eval (m := fun _ => a) (fun _ => ha) i
  have hi (i : ℕ) : IdentDistrib (fun w : MarkPath => w i) (fun w => w 0)
      (markColumn a) (markColumn a) :=
    ⟨(he i).measurable.aemeasurable,(he 0).measurable.aemeasurable,
      (he i).map_eq.trans (he 0).map_eq.symm⟩
  have h := (identDistrib_iid_tail (mark_independent ha) hi s).map_eq
  exact ⟨afterMark_meas s,h.trans Measure.map_id⟩

theorem hit_tail_probability {a : ℝ} (ha : 2 ≤ a) (j : ℕ) {B : Set MarkPath}
    (hb : MeasurableSet B) :
    (markColumn a).real (firstHit j ∩ afterMark (j+1) ⁻¹' B) =
      (markColumn a).real (firstHit j) * (markColumn a).real B := by
  let U := fun (w : MarkPath) (i : Fin (j+1)) => w i.val
  let ext := fun (x : Fin (j+1) → ℝ × ℝ) i => if hi : i < j+1 then x ⟨i,hi⟩ else 0
  have hm : Measurable ext := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i < j+1
    · simp only [ext,dif_pos h]; exact measurable_pi_apply _
    · simp only [ext,dif_neg h]; exact measurable_const
  let C := ext ⁻¹' firstHit j
  have hc := (firstHit_meas j).preimage hm
  have he : U ⁻¹' C = firstHit j := by
    ext w
    have hs (i : ℕ) (hi : i < j+1) : ext (U w) i = w i := by simp only [ext,U,dif_pos hi]
    change ((∀ i < j, (ext (U w) i).1 = 0) ∧ (ext (U w) j).1 = 1) ↔ _
    rw [hs j (by omega)]
    exact and_congr (forall_congr' fun i => forall_congr' fun hi => by
      rw [hs i (by omega)]) Iff.rfl
  let P := markColumn a
  have h : P (U ⁻¹' C ∩ afterMark (j+1) ⁻¹' B) = P (U ⁻¹' C) * P (afterMark (j+1) ⁻¹' B) :=
    (indep_iid_prefix_tail (fun i => measurable_pi_apply i) (mark_independent ha) (j+1)
      ).measure_inter_preimage_eq_mul C B hc hb
  unfold P at h
  rw [he,(afterMark_law ha _).measure_preimage hb.nullMeasurableSet] at h
  simp only [measureReal_def,h,ENNReal.toReal_mul]

theorem conditioned_column {m : Path} (hm : ∀ i, 2 ≤ m i)
    (i l j s : ℕ) (he : l = i → s = j+1) {B : Set MarkPath} (hb : MeasurableSet B) :
    (columns m).real (((fun w => w i) ⁻¹' firstHit j) ∩
      ((fun w => w l) ⁻¹' (afterMark s ⁻¹' B))) =
    (markColumn (m i)).real (firstHit j) * (markColumn (m l)).real B := by
  have ht := hb.preimage (afterMark_meas s)
  by_cases h : l = i
  · subst l
    rw [← preimage_inter, (column_map hm i).measureReal_preimage
      ((firstHit_meas j).inter ht).nullMeasurableSet,he rfl]
    exact hit_tail_probability (hm i) j hb
  have hi := (columns_indep hm).indepFun (Ne.symm h)
  rw [measureReal_def,hi.measure_inter_preimage_eq_mul _ _ (firstHit_meas _) ht,
    (column_map hm i).measure_preimage (firstHit_meas _).nullMeasurableSet,
    (column_map hm l).measure_preimage ht.nullMeasurableSet,
    (afterMark_law (hm l) s).measure_preimage hb.nullMeasurableSet,ENNReal.toReal_mul]
  rfl

end KacChapterSeven
