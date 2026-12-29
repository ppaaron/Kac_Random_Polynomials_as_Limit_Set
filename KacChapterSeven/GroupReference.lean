import KacChapterSeven.MarkDominance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {ι : Type} {D : Finset ι} {p : ι → ℝ} {S E U : Finset ℝ}
  {c l q : ℝ → ℝ} {L X H δ σ z : ℝ} {s : ℕ}
  (h : MarkBounds D p S E c l L X H δ s)
  (ha : Aligned (groupRetained S E l δ) U q (filteredAmp D p c) σ)

def hasReference (S E : Finset ℝ) (l : ℝ → ℝ) (b Q : ℝ) :=
  ∃ x ∈ S, x ∉ E ∧ b ≤ l x ∧ Q*x ≤ 1/8

include h ha in
theorem reference_lower {b Q : ℝ} (hr : hasReference S E l b Q)
    (hz : z ∈ Icc 1 Q) :
    4 * Real.exp (L*(b-1/2)) ≤
      |∑ y ∈ groupRetained S E l δ, weightedMark D p U q L z c l y| := by
  obtain ⟨x,hx,he,hb,hq⟩ := hr
  obtain ⟨y,hy,he',hl,hu,_⟩ := retain_first hx he l h.delta.le
  have hv := (h.space.2.2.1 _ (retained_sub _ _ _ _ hy)).1
  have hm : z*y ≤ 1/8 := (mul_le_mul hz.2 hu hv (zero_le_one.trans (hz.1.trans hz.2))).trans hq
  have hh : L*δ ≤ L := mul_le_of_le_one_right h.positive.le h.small
  rw [aligned_abs ha]
  refine le_trans ?_ ((h.bottom ha hy he' z).trans (Finset.single_le_sum
    (f:=fun y => |weightedMark D p U q L z c l y|) (fun _ _ => abs_nonneg _) hy))
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp 4 by
    linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp,hl]
  linarith only [mul_le_mul_of_nonneg_left hm h.positive.le,
    mul_le_mul_of_nonneg_left hb h.positive.le,h.large,hh]

include h ha in
theorem dominant_group {b Q t : ℝ} (hr : hasReference S E l b Q)
    (hz : z ∈ Icc 1 Q)
    (ht : |t - ∑ x ∈ S, weightedMark D p U q L z c l x| ≤ Real.exp (L*(b-1/2))) : t ≠ 0 := by
  intro ht'
  rw [ht',zero_sub,abs_neg] at ht
  let R := groupRetained S E l δ
  let W := weightedMark D p U q L z c l
  have hh : (∑ x ∈ S, W x) - (∑ x ∈ S \ R, W x) = ∑ x ∈ R, W x := by
    rw [←Finset.sum_sdiff (f:=W) (retained_sub S E l δ)]
    ring
  have he := abs_sub (∑ x ∈ S, W x) (∑ x ∈ S \ R, W x)
  rw [hh] at he
  have hd := discarded_group h ha hz.1
  have hs := reference_lower h ha hr hz
  change |∑ x ∈ S, W x| ≤ _ at ht
  change |∑ x ∈ S \ R, W x| ≤ |∑ x ∈ R, W x|/4 at hd
  change _ ≤ |∑ x ∈ R, W x| at hs
  linarith only [he,ht,hd,hs,Real.exp_pos (L*(b-1/2))]

end KacChapterSeven
