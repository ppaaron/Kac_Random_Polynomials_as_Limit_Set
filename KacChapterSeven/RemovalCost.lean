import KacChapterSeven.SpacingCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {S : Finset ℝ} {H X : ℝ}

def removalLoss (p v x : ℝ) := if x = v then 0 else max 0 (-Real.log |lossFactor p x|)

theorem removalLoss_nonneg (p v x : ℝ) : 0 ≤ removalLoss p v x := by
  unfold removalLoss
  split
  · exact le_rfl
  exact le_max_left _ _

theorem removalLoss_cost (h : SpacingBudget S X H) {p v : ℝ} (hp : 0 ≤ p)
    (hv : v ∈ S) (hs : ∀ x ∈ S, |v-p| ≤ |x-p|) :
    (∑ x ∈ S, removalLoss p v x) ≤ H := by
  rw [←Finset.sum_erase_add _ _ hv,show removalLoss p v v = 0 by simp [removalLoss],add_zero]
  refine le_trans ?_ (h.2.2.2 _ hv)
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  have hf := nearest_factor (h.2.2.1 x hx) (h.2.2.1 v hv) hne hp (hs _ hx)
  rw [removalLoss,if_neg hne,pitch_symmetric]
  refine max_le (pitch_nonneg (h.2.2.1 x hx) (h.2.2.1 v hv) hne) ?_
  linarith only [(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hf)).mpr hf]

theorem removalLoss_factor {p v x : ℝ} (hs : |v-p| ≤ |x-p|) (hx : x ≠ v) (hp : 0 ≤ p) :
    Real.exp (-removalLoss p v x) ≤ |lossFactor p x| := by
  have ht : x ≠ p := by
    rintro rfl
    rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hs
    exact hx hs.symm
  have hl : 0 < |lossFactor p x| :=
    abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr ht) (by positivity))
  rw [←Real.le_log_iff_exp_le hl,removalLoss,if_neg hx,neg_le]
  exact le_max_right _ _

variable {ι : Type} {D : Finset ι} {p v : ι → ℝ}

theorem SpacingBudget.loss_sum (h : SpacingBudget S X H) (hp : ∀ i ∈ D, 0 ≤ p i)
    (hv : ∀ i ∈ D, v i ∈ S ∧ ∀ x ∈ S, |v i-p i| ≤ |x-p i|) :
    (∑ x ∈ S, ∑ i ∈ D, removalLoss (p i) (v i) x) ≤ D.card*H := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ H (fun i hi =>
    removalLoss_cost h (hp i hi) (hv i hi).1 (hv i hi).2)).trans_eq (nsmul_eq_mul _ _)

theorem safe_removals (h : SpacingBudget S X H) (hs : S.Nonempty)
    (hp : ∀ i ∈ D, 0 ≤ p i) {d : ℝ} (hd : 0 < d) :
    ∃ E ⊆ S, (E.card:ℝ) ≤ D.card + D.card*H/d ∧
      ∀ x ∈ S, x ∉ E → Real.exp (-d) ≤ |groupWeight D p x| := by
  classical
  choose v hv using fun i => Finset.exists_min_image S (fun x => |x-p i|) hs
  let B := S.filter fun x => d < ∑ i ∈ D, removalLoss (p i) (v i) x
  have hb : (B.card:ℝ) ≤ D.card*H/d := by
    rw [le_div_iff₀ hd,←nsmul_eq_mul,←Finset.sum_const]
    exact (Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => removalLoss_nonneg _ _ _))).trans
        (h.loss_sum hp (fun i _ => hv i)))
  refine ⟨D.image v ∪ B,Finset.union_subset (Finset.image_subset_iff.mpr (fun i _ => (hv i).1))
    (Finset.filter_subset _ _),?_,?_⟩
  · have hu := (Finset.card_union_le (D.image v) B).trans (Nat.add_le_add_right
      Finset.card_image_le _)
    exact (Nat.cast_le (α:=ℝ) |>.mpr hu).trans (by rw [Nat.cast_add]; gcongr)
  intro x hx hn
  apply weight_lower (c:=fun i => removalLoss (p i) (v i) x) x
  · exact le_of_not_gt fun hh => hn (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hx,hh⟩))
  intro i hi
  exact removalLoss_factor ((hv i).2 x hx)
    (fun he => hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,he.symm⟩))) (hp i hi)

end KacChapterSeven
