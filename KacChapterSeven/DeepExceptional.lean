import KacChapterSeven.MarkedTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def deepFailure (m b : Path) (L : ℝ) (k i : ℕ) :=
  let N := horizon m k i
  let H := layerLevel L b i / 10
  laterMark k N ∪ (earlyCross b k N H 1 ∪ earlyCross b k N H (-1))

theorem deep_failure_prob {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L)
    (k : ℕ) : (tableLaw m).real (⋃ i ∈ deep k, deepFailure m b L k i) ≤
      404 * Real.exp (-(8*width k)) := by
  have he (i : ℕ) (hi : i ∈ deep k) :
      (tableLaw m).real (deepFailure m b L k i) ≤ 404 * Real.exp (-(9*width k)) := by
    apply (measureReal_union_le _ _).trans
    apply (add_le_add (later_deep hp (by linarith) hi)
      ((measureReal_union_le _ _).trans (add_le_add (early_deep hp hL hi (by norm_num : |(1:ℝ)|=1))
        (early_deep hp hL hi (by norm_num : |(-1:ℝ)|=1))))).trans
    exact le_of_eq (by ring)
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : ((deep k).card:ℝ) ≤ Real.exp (width k) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [← block_size]
    exact Nat.cast_le.mpr (Finset.card_le_card (deep_in_block k))
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [mul_left_comm,← Real.exp_add,show width k + -(9*width k) = -(8*width k) by ring]

theorem deep_success {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ i ∈ deep k, w ∉ deepFailure m b L k i := by
  letI := table_probability (all_scales hp (by linarith))
  have h : Summable (fun k => (tableLaw m).real (⋃ i ∈ deep k, deepFailure m b L k i)) := by
    apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (deep_failure_prob hp hL)
    have hh := (summable_geometric_of_lt_one (Real.exp_pos (-8)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_right (Real.exp (-8))
    apply (hh.mul_left 404).congr
    intro k
    rw [← Real.exp_nat_mul,← Real.exp_add,width]
    congr 2
    ring
  filter_upwards [ae_eventually_notMem_of_summable_measureReal h] with w hw
  filter_upwards [hw] with k hk
  exact fun i hi hbad => hk (mem_iUnion₂.mpr ⟨i,hi,hbad⟩)

theorem prefix_block_difference (b : Path) (k : ℕ) (w : MarkSpace) :
    clusterPrefix b (k+1) w = clusterPrefix b k w + ∑ l ∈ block k, Z b l w.2 := by
  unfold clusterPrefix block
  rw [add_assoc,Finset.sum_range_add_sum_Ico _ (first_strict.monotone (Nat.le_succ k))]

theorem before_later {m b : Path} {L : ℝ} {k i N : ℕ} {w : MarkTable}
    (hw : w ∉ deepFailure m b L k i) (hN : N ≤ horizon m k i) (t : ℝ) :
    (∑ j ∈ Finset.range N, byDegree b w j * t^j) =
      (∑ j ∈ Finset.range N, clusterPrefix b k (w j) * t^j) +
        clusterPolynomial b (byLayer w) k N t := by
  rw [clusterPolynomial]
  unfold layerPolynomial
  rw [Finset.sum_comm (s := block k),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have he : byDegree b w j = clusterPrefix b (k+1) (w j) := by
    apply completeMarks_agree
    intro l hl
    exact by_contra fun h => hw (Or.inl ⟨j,(Finset.mem_range.mp hj).trans_le hN,l,hl,h⟩)
  rw [he,prefix_block_difference,add_mul,Finset.sum_mul]
  rfl

end KacChapterSeven
