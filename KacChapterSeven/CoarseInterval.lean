import KacChapterSeven.BlockDeviation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem fragment_diff {x g : Path} {n d : ℕ}
    (hx : FragmentBound d n x) (hg : FragmentBound d n g) {j : ℕ} (hj : j ≤ n) :
    |kacIntervalDifference x g (j/d*d) j| ≤ 64*logHorizon n*√d := by
  rw [kacIntervalDifference,Finset.sum_sub_distrib]
  apply (abs_sub _ _).trans
  linarith only [hx j hj,hg j hj]

theorem whole_interval_control {x g : Path} {n d : ℕ} {A : ℝ}
    (hd : 0 < d) (hn : 1 ≤ logHorizon n) (ha : 0 ≤ A) (hs : blockSlope A n ≤ 1)
    (hx : FragmentBound d n x) (hg : FragmentBound d n g)
    (hb : ∀ i ≤ n, ∀ j ≤ n, i ≤ j → |kacIntervalDifference x g (i*d) (j*d)| ≤
      growingBlockDeviation (fun _ => d) A (1/16) 1 n i j) :
    IntervalControl n (blockSlack d n) (blockSlope A n) x g := by
  intro i j hi hj
  have h₁ := fragment_diff hx hg (hi.trans hj)
  have h₂ := fragment_diff hx hg hj
  have h₃ := (hb _ ((Nat.div_le_self i d).trans (hi.trans hj)) _
    ((Nat.div_le_self j d).trans hj) (Nat.div_le_div_right hi)).trans
    (coarse_deviation hd hn ha hs)
  have he : kacIntervalDifference x g i j = kacIntervalDifference x g (i/d*d) (j/d*d) +
      kacIntervalDifference x g (j/d*d) j - kacIntervalDifference x g (i/d*d) i := by
    unfold kacIntervalDifference
    rw [Finset.sum_Ico_eq_sub _ hi,Finset.sum_Ico_eq_sub _
      (Nat.mul_le_mul_right d (Nat.div_le_div_right hi)),Finset.sum_Ico_eq_sub _ (Nat.div_mul_le_self j d),
      Finset.sum_Ico_eq_sub _ (Nat.div_mul_le_self i d)]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) h₁).trans
  unfold blockSlack
  linarith only [h₂,h₃,mul_nonneg (horizon_pos n).le (Real.sqrt_nonneg (d:ℝ))]

theorem constant_difference {d : ℕ} (hd : ∀ _k : ℕ, 0 < d)
    (X : ℕ → Fin d → ℝ) {i j : ℕ} (hi : i ≤ j) :
    (∑ l ∈ Finset.Ico (i*d) (j*d), concatenateGrowingBlocks (d:=fun _ => d) hd X l)
      = ∑ k ∈ Finset.Ico i j, ∑ l, X k l := by
  have hf (k : ℕ) : growingBlockStart (fun _ => d) k = k*d := by
    simp only [growingBlockStart,Finset.sum_const,Finset.card_range,smul_eq_mul]
  rw [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right d hi), Finset.sum_Ico_eq_sub _ hi,
    ←hf j,←hf i,sum_range_growingBlockStart,sum_range_growingBlockStart]

end KacChapterSeven
