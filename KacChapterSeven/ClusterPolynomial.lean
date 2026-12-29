import KacChapterSeven.ColumnSupport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def layerPolynomial (b : Path) (w : MarkColumns) (l N : ℕ) (t : ℝ) :=
  ∑ p ∈ Finset.range N, marked (b l) (w l p) * t^p

def clusterPolynomial (b : Path) (w : MarkColumns) (k N : ℕ) (t : ℝ) :=
  ∑ l ∈ block k, layerPolynomial b w l N t

def firstContribution (b : Path) (w : MarkColumns) (i : ℕ) (t : ℝ) :=
  let j := firstIndex (w i)
  marked (b i) (w i j) * t^j

theorem abs_layer_tail (b : Path) (w : MarkColumns) (l N s : ℕ) (t : ℝ) :
    |layerPolynomial b w l N t - layerPolynomial b w l (min N s) t| ≤
    |b l| * |t|^s * discounted |t| N (afterMark s (w l)) := by
  have h (p : ℕ) : 0 ≤ ‖marked 1 (afterMark s (w l) p)‖ * |t|^p := by positivity
  rcases le_total N s with hn|hn
  · rw [min_eq_left hn,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => h p)
  rw [min_eq_right hn]
  have he : layerPolynomial b w l N t - layerPolynomial b w l s t =
      ∑ p ∈ Finset.range (N-s), marked (b l) (w l (s+p))*t^(s+p) := by
    unfold layerPolynomial
    nth_rw 1 [← Nat.add_sub_of_le hn]
    rw [Finset.sum_range_add,add_sub_cancel_left]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs : discounted |t| (N-s) (afterMark s (w l)) ≤ discounted |t| N (afterMark s (w l)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) (fun p _ _ => h p)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold discounted
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  simp only [marked,abs_mul,abs_pow,afterMark,one_mul,Real.norm_eq_abs,pow_add]
  exact le_of_eq (by ring)

theorem initial_segment {L : ℝ} {m b : Path} {w : MarkColumns} {k i l N : ℕ}
    (hv : validMarks w) (hi : i ∈ block k) (hl : l ∈ block k)
    (hg : w ∈ ordinaryGood L m i) (hN : firstIndex (w i) < N) (t : ℝ) :
    layerPolynomial b w l (min N (tailStart i l (firstIndex (w i)))) t =
      if l = i then firstContribution b w i t else 0 := by
  have hh := (position_info hg.1).1
  rcases lt_trichotomy l i with h|h|h
  · simp [tailStart,h,h.ne,layerPolynomial]
  · subst l
    rw [if_pos rfl,tailStart,if_neg (lt_irrefl _),if_pos rfl,min_eq_right hN,
      layerPolynomial,Finset.sum_range_succ]
    have hz : (∑ p ∈ Finset.range (firstIndex (w i)), marked (b i) (w i p)*t^p) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [marked,hh.1 p (Finset.mem_range.mp hp)]
    rw [hz,zero_add]
    rfl
  · rw [if_neg h.ne',layerPolynomial]
    apply Finset.sum_eq_zero
    intro p hp
    have he := no_intervening_hits hv hi hl hg.1 h p
      ((Finset.mem_range.mp hp).trans_le (min_le_right _ _))
    simp [marked,he]

theorem cluster_concentration {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) {w : MarkColumns} {i k N : ℕ}
    (hv : validMarks w) (hi : i ∈ Finset.Ico (firstLayer k) (firstLayer k+(k+1)))
    (hc : 10^8 ≤ m i) (hg : w ∈ ordinaryGood L m i) (hN : firstIndex (w i) < N)
    {t : ℝ} (ht : |t| = markSample L w i) :
    |clusterPolynomial b w k N t - firstContribution b w i t| ≤ 0.4 * layerLevel L b i := by
  have him : i ∈ block k := by
    unfold block
    rw [firstLayer]
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
      (Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩
  let F := fun l => layerPolynomial b w l (min N (tailStart i l (firstIndex (w i)))) t
  have he : (∑ l ∈ block k, F l) = firstContribution b w i t := by
    apply (Finset.sum_congr rfl (fun l hl => initial_segment (b := b) hv him hl hg hN t)).trans
    simp [him]
  rw [← he,clusterPolynomial,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (cluster_residual hp hL hi hc hg N)
  apply Finset.sum_le_sum
  intro l _
  have hh := abs_layer_tail b w l N (tailStart i l (firstIndex (w i))) t
  rw [ht] at hh
  exact hh

end KacChapterSeven
