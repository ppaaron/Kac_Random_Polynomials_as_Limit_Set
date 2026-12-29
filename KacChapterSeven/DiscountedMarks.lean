import KacChapterSeven.ColumnTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def discounted (y : ℝ) (N : ℕ) (w : MarkPath) :=
  ∑ p ∈ Finset.range N, ‖marked 1 (w p)‖ * y^p

def massExcess (a y R : ℝ) := ⋃ N : ℕ, {w | R / (a*(1-y)) < discounted y N w}

theorem discounted_meas (y : ℝ) (N : ℕ) : Measurable (discounted y N) := by
  unfold discounted marked
  fun_prop

theorem massExcess_meas (a y R : ℝ) : MeasurableSet (massExcess a y R) :=
  MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (discounted_meas _ _)

theorem discounted_expected {a y : ℝ} (ha : 2 ≤ a) (hy : y ∈ Ico (0:ℝ) 1) (N : ℕ) :
    Integrable (discounted y N) (markColumn a) ∧
    (∫ w, discounted y N w ∂markColumn a) ≤ 2/(a*(1-y)) := by
  letI := column_prob ha
  have ha' : 0 < a := by linarith
  have h₁ := hy.1
  have h₂ := sub_pos.mpr hy.2
  have he (i : ℕ) : MeasurePreserving (fun w : MarkPath => w i) (markColumn a) (markLaw a) :=
    marks_eval (m := fun _ => a) (fun _ => ha) i
  have hi (i : ℕ) : Integrable (fun w => ‖marked 1 (w i)‖ * y^i) (markColumn a) :=
    (((marked_mem 1 a).comp_measurePreserving (he i)).integrable (by norm_num)).norm.mul_const _
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  unfold discounted
  rw [integral_finset_sum _ (fun i _ => hi i)]
  have hterm (i) : (∫ w, ‖marked 1 (w i)‖ * y^i ∂markColumn a) = (3/2 * (1/a))*y^i := by
    rw [integral_mul_const]
    have h := (he i).hasLaw.integral_comp (show AEStronglyMeasurable
      (fun z => ‖marked 1 z‖) (markLaw a) by unfold marked; fun_prop)
    simp only [Function.comp_apply] at h
    rw [h,marked_norm ha,abs_one]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hs := hasSum_geometric_of_lt_one hy.1 hy.2
  have hu := (hs.summable.sum_le_tsum (Finset.range N) (fun _ _ => pow_nonneg hy.1 _)).trans_eq
    hs.tsum_eq
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  field_simp
  norm_num

theorem massExcess_prob {a y R : ℝ} (ha : 2 ≤ a) (hy : y ∈ Ico (0:ℝ) 1) (hR : 0 < R) :
    (markColumn a).real (massExcess a y R) ≤ 2/R := by
  letI := column_prob ha
  have ha' : 0 < a := by linarith
  have h₁ := hy.1
  have h₂ := sub_pos.mpr hy.2
  let H := R / (a*(1-y))
  have hp : 0 < H := by unfold H; positivity
  let E := fun N => {w | H < discounted y N w}
  have hmeas (N : ℕ) : MeasurableSet (E N) :=
    measurableSet_lt measurable_const (discounted_meas _ _)
  have hmono : Monotone E := by
    intro n l h w hw
    change H < discounted y l w
    apply lt_of_lt_of_le (show H < discounted y n w from hw)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)
  change ((markColumn a) (⋃ N, E N)).toReal ≤ _
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr ?_
  change (markColumn a).real (E N) ≤ _
  obtain ⟨hi,hb⟩ := discounted_expected ha hy N
  apply le_of_mul_le_mul_right _ hp
  rw [show 2/R*H = 2/(a*(1-y)) by unfold H; field_simp,← smul_eq_mul,
    ← integral_indicator_const H (hmeas N)]
  apply le_trans _ hb
  apply integral_mono ((integrable_const _).indicator (hmeas N)) hi
  intro w
  by_cases hw : w ∈ E N
  · rw [indicator_of_mem hw]
    exact le_of_lt hw
  · rw [indicator_of_notMem hw]
    exact Finset.sum_nonneg fun _ _ => by positivity

end KacChapterSeven
