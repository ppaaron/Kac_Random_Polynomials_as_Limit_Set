import KacChapterSeven.SplitTable

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def restoredCoeff (m b a : Path) (w : MarkTable) : Path :=
  fun j => localVariable m b j w + a j

theorem restored_signed (m b a : Path) (w : MarkTable) (σ : ℝ) :
    (fun j => σ^j * restoredCoeff m b a w j) = restoredRow m b σ w a :=
  funext (fun _ => mul_add _ _ _)

theorem split_entry_eval (b : Path) {r N : ℕ} (x y : MarkSpace)
    (hy : ∀ i ≥ N, (y.2 i).1 = 0) :
    completeMarks b (splitEntry r (x,y)) =
      truncatedCoeff b r x + ∑ i ∈ Finset.Ico r N, markTerm b y i := by
  let z := splitEntry r (x,y)
  let K := max r N
  let f := fun j => Z b j z.2
  have hf (i : ℕ) (hi : i ∉ Finset.range K) : f i = 0 := by
    have hi' : K ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    have h₁ := (le_max_left r N).trans hi'
    have h₂ := (le_max_right r N).trans hi'
    simp [f,z,splitEntry,Z,marked,not_lt.mpr h₁,hy i h₂]
  have he : completeMarks b z = z.1 + ∑ i ∈ Finset.range K, f i :=
    congrArg (z.1 + ·) ((summable_of_ne_finset_zero hf).hasSum.tendsto_sum_nat.limsup_eq.trans
      (tsum_eq_sum hf))
  have h₁ : ∑ i ∈ Finset.range r, f i = ∑ i ∈ Finset.range r, Z b i x.2 :=
    Finset.sum_congr rfl fun i hi => by simp only [f,z,splitEntry,Z,if_pos (Finset.mem_range.mp hi)]
  have h₂ : ∑ i ∈ Finset.Ico r K, f i = ∑ i ∈ Finset.Ico r N, markTerm b y i := by
    have hI : Finset.Ico r K = Finset.Ico r N := by
      ext i
      simp only [Finset.mem_Ico,K]
      omega
    rw [hI]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f,z,splitEntry,Z,marked,markTerm,if_neg (not_lt.mpr (Finset.mem_Ico.mp hi).1)]
  rw [he,← Finset.sum_range_add_sum_Ico f (le_max_left r N),h₁,h₂,←add_assoc]
  rfl

theorem split_coefficients_eval {m b : Path} {L A : ℝ} {n : ℕ} {y : MarkTable}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hv : validMarks (byLayer y))
    (ha : y ∉ advanceFailure m n A) (x : MarkTable) {j : ℕ} (hj : j ≤ n) :
    byDegree b (splitTable m (x,y)) j =
      restoredCoeff m b (earlyPart m b (tableLimit A n) y) x j := by
  apply split_entry_eval
  intro i hi
  exact (hv i j).1.resolve_right fun h => (flag_below_limit hp hL hv ha hj h).not_ge hi

end KacChapterSeven
