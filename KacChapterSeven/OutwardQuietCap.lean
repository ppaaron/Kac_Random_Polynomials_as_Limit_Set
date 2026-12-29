import KacChapterSeven.OutwardDrift

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def beyond (k : ℕ) := {x : ℝ | scale k < |x + shift|}

theorem beyond_meas (k : ℕ) : MeasurableSet (beyond k) :=
  measurableSet_lt measurable_const (measurable_id.add_const shift).abs

theorem beyond_prob {k : ℕ} (hk : 16000 ≤ scale k) :
    outwardLaw.real (beyond k) ≤ errorConstant / (scale k * height k) := by
  let a := scale k
  have ha : 0 < a := by unfold a; linarith
  have hh := height_pos k
  let B := {y : ℝ | a < |y|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_id.abs
  let f := B.indicator (fun _ => a)
  have hf : Measurable f := measurable_const.indicator hB
  have hz (y) (hy : |y| ≤ a) : f y = 0 := indicator_of_notMem (show y ∉ B from not_lt.mpr hy) _
  have hm (y) : |f y| ≤ a := by
    by_cases h : y ∈ B
    · simp [f,h,abs_of_pos ha]
    · simp [f,h,ha.le]
  have hw (y) : |f y| ≤ weight y := by
    rcases le_or_gt |y| a with h|h
    · rw [hz y h,abs_zero]; unfold weight; positivity
    · unfold weight; linarith only [h,hm y]
  have hr : (∫ y, f y ∂rawOutward) ≤ rawTailConstant / height k := by
    have ht := (abs_le.mp (raw_tail_test hk hf hz hw)).2
    have hc := div_le_div_of_nonneg_right (positivePart_cap hf hm) ha.le
    rw [div_right_comm,div_self ha.ne'] at hc
    change (∫ y, f y ∂positivePart (scale k)) / scale k ≤ 1/height k at hc
    unfold rawTailConstant
    rw [add_div]
    linarith only [ht,hc,div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hh.le]
  have he : outwardLaw.real (beyond k) * a = normalizer * (∫ y, f y ∂rawOutward) := by
    rw [measureReal_def,outwardLaw,Measure.map_apply (by fun_prop) (beyond_meas k)]
    change (outwardY ((fun y => y-shift) ⁻¹' beyond k)).toReal * a = _
    rw [show (fun y => y-shift) ⁻¹' beyond k = B by ext; simp [beyond,B,a]]
    have h := integral_indicator_const (μ := outwardY) a hB
    rw [smul_eq_mul] at h
    change outwardY.real B * a = _
    rw [← h,outwardY,integral_smul_measure,smul_eq_mul]
    rfl
  have hu := he.le.trans (mul_le_mul_of_nonneg_left hr normalizer_pos.le)
  rw [← mul_div_assoc] at hu
  have hc := errorConstant_pos
  change _ ≤ errorConstant / (a * height k)
  rw [le_div_iff₀ (by positivity),← mul_assoc]
  have h := (le_div_iff₀ hh).mp hu
  unfold errorConstant at *
  linarith only [hc,h]

def safeBefore (k m : ℕ) := {x : Path | ∀ i < m, |x i + shift| ≤ scale k}

theorem safe_meas (k m : ℕ) : MeasurableSet (safeBefore k m) := by
  unfold safeBefore
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_pi_apply i).add_const _).abs measurable_const

theorem safe_local (k m : ℕ) : DependsBefore m (safeBefore k m) := by
  intro x y h
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem safe_prob : ∀ᶠ k in atTop, ∀ m ≤ trials k, outP.real (safeBefore k m)ᶜ ≤ 1/4 := by
  letI := outP_probability
  filter_upwards [trials_bounds,scale_tendsto.eventually (eventually_ge_atTop 16000)] with k ht hk
  intro m hm
  let E := fun i => (fun x : Path => x i) ⁻¹' beyond k
  have hs : (safeBefore k m)ᶜ ⊆ ⋃ i ∈ Finset.range m, E i := by
    intro x hx
    change ¬ ∀ i < m, |x i + shift| ≤ scale k at hx
    push Not at hx
    obtain ⟨i,hi,hi'⟩ := hx
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hi'⟩
  have he (i : ℕ) : outP.real (E i) ≤ errorConstant / (scale k * height k) :=
    ((out_eval i).measureReal_preimage (beyond_meas k).nullMeasurableSet).le.trans (beyond_prob hk)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => he i).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have hh := height_pos k
  have hc := errorConstant_pos
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans ht.2.1) (by positivity)).trans
  field_simp
  norm_num

end KacChapterSeven
