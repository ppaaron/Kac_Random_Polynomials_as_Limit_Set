import KacChapterSeven.MarkedWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {ι : Type} {D : Finset ι} {p : ι → ℝ} {S E U : Finset ℝ}
  {c l q : ℝ → ℝ} {L X H δ σ z : ℝ} {s : ℕ}
  (h : MarkBounds D p S E c l L X H δ s)
  (ha : Aligned (groupRetained S E l δ) U q (filteredAmp D p c) σ)

include ha in
theorem aligned_abs (z : ℝ) :
    |∑ x ∈ groupRetained S E l δ, weightedMark D p U q L z c l x| =
    ∑ x ∈ groupRetained S E l δ, |weightedMark D p U q L z c l x| := by
  have he (x : ℝ) (hx : x ∈ groupRetained S E l δ) :
      0 ≤ σ * weightedMark D p U q L z c l x := by
    have hv := mul_nonneg (ha.2.2.2 x hx) (Real.exp_pos (L*(l x-z*x))).le
    unfold weightedMark markValue
    unfold filteredAmp at hv
    linarith only [hv]
  rw [←one_mul |∑ x ∈ groupRetained S E l δ, weightedMark D p U q L z c l x|,
    ←ha.2.2.1,←abs_mul,Finset.mul_sum,abs_of_nonneg (Finset.sum_nonneg he)]
  apply Finset.sum_congr rfl
  intro x hx
  exact (abs_of_nonneg (he x hx)).symm.trans (by rw [abs_mul,ha.2.2.1,one_mul])

include h ha in
theorem discarded_weight {x : ℝ} (hx : x ∈ S) (he : x ∉ groupRetained S E l δ)
    (hz : 1 ≤ z) :
    |weightedMark D p U q L z c l x| ≤ Real.exp (-(L*δ/2)) *
      |∑ y ∈ groupRetained S E l δ, weightedMark D p U q L z c l y| := by
  obtain ⟨y,hy,he',hl,hd⟩ := discarded_later hx he h.delta.le
  rw [aligned_abs ha]
  refine (h.top ha hx z).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left ((h.bottom ha hy he' z).trans
      (Finset.single_le_sum (f:=fun y => |weightedMark D p U q L z c l y|)
        (fun _ _ => abs_nonneg _) hy)) (Real.exp_pos _).le))
  rw [←Real.exp_add,Real.exp_le_exp,hl]
  have hv := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.delta.le hz) h.positive.le
  linarith only [hv,h.large,mul_lt_mul_of_pos_left hd
    (mul_pos h.positive (zero_lt_one.trans_le hz))]

include h ha in
theorem discarded_group (hz : 1 ≤ z) :
    |∑ x ∈ S \ groupRetained S E l δ, weightedMark D p U q L z c l x| ≤
      |∑ y ∈ groupRetained S E l δ, weightedMark D p U q L z c l y| / 4 := by
  let W := weightedMark D p U q L z c l
  let R := groupRetained S E l δ
  have hb : ((S \ R).card:ℝ) * Real.exp (-(L*δ/2)) ≤ 1/4 := by
    have hc : ((S \ R).card:ℝ) ≤ Real.exp (L*δ/100) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans h.count
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,←neg_neg (L*δ/100+ -(L*δ/2)),Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith only [h.large,Real.add_one_le_exp (-(L*δ/100+ -(L*δ/2)))])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(L*δ/2)) * |∑ y ∈ R, W y|) ?_).trans ?_
  · intro i hi
    exact discarded_weight h ha (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2 hz
  rw [nsmul_eq_mul,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)

end KacChapterSeven
