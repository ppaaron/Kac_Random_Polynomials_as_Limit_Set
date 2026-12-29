import KacChapterSeven.JointSlice
import KacChapterSeven.AvailableMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def samplePrefix (b : Path) (L : ℝ) (n T : ℕ) (σ : ℝ) (z : GapWorld) : Path :=
  fun j => σ^j*truncatedCoeff b T (gapSplice L (gapTrim n) n z j)

theorem samplePrefix_meas (b : Path) (L : ℝ) (n T : ℕ) (σ : ℝ) :
    Measurable (samplePrefix b L n T σ) := by
  apply measurable_pi_lambda
  intro j
  have hz : Measurable (fun z => gapSplice L (gapTrim n) n z j) := by
    unfold gapSplice spliceRow splitEntry
    split_ifs
    · apply Measurable.prodMk
      · fun_prop
      apply measurable_pi_lambda
      intro i
      split_ifs <;> fun_prop
    fun_prop
  exact measurable_const.mul ((truncatedCoeff_meas b T).comp hz)

theorem splice_fresh_base (L H : ℝ) (n : ℕ) (i : ℕ × ℕ) (z : GapWorld) (u : ℝ) (j : ℕ) :
    (gapSplice L H n (freshPair i z u) j).1 = (gapSplice L H n z j).1 := by
  unfold gapSplice spliceRow
  split_ifs
  · rfl
  exact fresh_pair_base _ _ _ _

theorem splice_fresh_other (L H : ℝ) (n : ℕ) {i j : ℕ × ℕ} (h : j ≠ i)
    (z : GapWorld) (u : ℝ) :
    tableEntry j (gapSplice L H n (freshPair i z u)) = tableEntry j (gapSplice L H n z) := by
  have he : tableEntry j (freshPair i z u).2 = tableEntry j z.2 :=
    Prod.ext (fresh_pair_flag i j z u) ((fresh_pair_mark i j z u).trans (if_neg h))
  unfold tableEntry gapSplice spliceRow splitEntry
  split_ifs
  · simp only
    split_ifs
    · rfl
    exact he
  exact he

theorem samplePrefix_later (b : Path) (L : ℝ) (n T : ℕ) (σ : ℝ)
    {i : ℕ × ℕ} (hi : T ≤ i.1) (z : GapWorld) (u : ℝ) :
    samplePrefix b L n T σ (freshPair i z u) = samplePrefix b L n T σ z := by
  ext j
  unfold samplePrefix truncatedCoeff
  rw [splice_fresh_base]
  congr 2
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hj : (a,j) ≠ i := fun h => (Nat.not_le.mpr (Finset.mem_range.mp ha))
    (show T ≤ a from hi.trans_eq (congrArg Prod.fst h).symm)
  exact congrArg (marked (b a)) (splice_fresh_other L (gapTrim n) n hj z u)

end KacChapterSeven
