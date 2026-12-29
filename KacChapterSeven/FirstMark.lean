import KacChapterSeven.InwardLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- Here the column index runs over coefficients of the polynomial. -/
def markColumn (a : ℝ) : Measure MarkPath := marks (fun _ => a)
def firstHit (j : ℕ) := {w : MarkPath | (∀ i < j, (w i).1 = 0) ∧ (w j).1 = 1}

theorem column_prob {a : ℝ} (ha : 2 ≤ a) : IsProbabilityMeasure (markColumn a) :=
  marks_prob (fun _ => ha)

theorem firstHit_meas (j : ℕ) : MeasurableSet (firstHit j) := by
  unfold firstHit
  simp only [setOf_and,setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_) ?_
  · exact (measurable_pi_apply _).fst (measurableSet_singleton _)
  · exact (measurable_pi_apply _).fst (measurableSet_singleton _)

theorem firstHit_disjoint : Pairwise (fun i j => Disjoint (firstHit i) (firstHit j)) := by
  have h (i j : ℕ) (hij : i < j) : Disjoint (firstHit i) (firstHit j) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact zero_ne_one ((hj.1 i hij).symm.trans hi.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hi|hi
  · exact h _ _ hi
  · exact (h _ _ hi).symm

theorem firstHit_mass {a : ℝ} (ha : 2 ≤ a) (j : ℕ) :
    markColumn a (firstHit j) = ENNReal.ofReal (1/a) * ENNReal.ofReal (1-1/a)^j := by
  letI := mark_prob ha
  letI := uniform_prob
  let T := fun i : ℕ => ({if i = j then 1 else 0} : Set ℝ) ×ˢ (univ : Set ℝ)
  have he : firstHit j = (↑(Finset.range (j+1)) : Set ℕ).pi T := by
    ext w
    constructor
    · intro h i hi
      have hi' := Finset.mem_range.mp hi
      change (w i).1 = (if i = j then 1 else 0) ∧ True
      refine ⟨?_,trivial⟩
      split
      · next hij => exact hij.symm ▸ h.2
      · exact h.1 _ (by omega)
    · intro h
      constructor
      · intro i hi
        have h' := (h i (Finset.mem_range.mpr (by omega))).1
        simpa only [mem_singleton_iff,if_neg hi.ne] using h'
      · have h' := (h j (Finset.mem_range.mpr (by omega))).1
        simpa using h'
  have hm (i) : markLaw a (T i) = if i = j then ENNReal.ofReal (1/a) else
      ENNReal.ofReal (1-1/a) := by
    change (activation a |>.prod intervalUniform) (_ ×ˢ univ) = _
    rw [Measure.prod_prod,measure_univ,mul_one]
    split <;> simp [activation]
  rw [he,markColumn,marks,Measure.infinitePi_pi _ (t := T)
    (fun _ _ => (measurableSet_singleton _).prod MeasurableSet.univ),Finset.prod_range_succ]
  simp_rw [hm]
  rw [if_pos trivial,Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (1-1/a))
    (fun i hi => if_neg (Finset.mem_range.mp hi).ne),Finset.prod_const,Finset.card_range,mul_comm]

theorem hit_series {a : ℝ} (ha : 2 ≤ a) {f : ℕ → ℕ} (hf : Function.Injective f) :
    markColumn a (⋃ j, firstHit (f j)) =
      ENNReal.ofReal (1/a) * ∑' j, ENNReal.ofReal (1-1/a)^(f j) := by
  rw [measure_iUnion (fun _ _ h => firstHit_disjoint (hf.ne h)) (fun _ => firstHit_meas _)]
  simp_rw [firstHit_mass ha]
  exact ENNReal.tsum_mul_left

theorem hit_ae {a : ℝ} (ha : 2 ≤ a) :
    ∀ᵐ w ∂markColumn a, ∃ j, w ∈ firstHit j := by
  letI := column_prob ha
  have h : 0 < a := by linarith
  have h' : 1/a ≤ 1 := (div_le_one h).mpr (by linarith)
  have ht := hit_series ha (f := fun j => j) Function.injective_id
  rw [ENNReal.tsum_geometric,← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (sub_nonneg.mpr h'),
    sub_sub_cancel,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top] at ht
  rw [ae_iff,show {w | ¬∃ j, w ∈ firstHit j} = (⋃ j, firstHit j)ᶜ by
    ext; simp,prob_compl_eq_one_sub (MeasurableSet.iUnion firstHit_meas),ht,tsub_self]

end KacChapterSeven
