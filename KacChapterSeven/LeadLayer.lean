import KacChapterSeven.FamilyEstimate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem leadPrice_sqrt {m : Path} (hm : ∀ i, 2 ≤ m i) (D : ℝ) (i j : ℕ) :
    leadPrice m D (i,j) ≤ 6/√(m i)*(√((j:ℝ)+1)-√(j:ℝ)) := by
  have h := leadPrice_bound hm D i j
  have hi : 0 < m i := by linarith [hm i]
  rw [leadDistance,neg_sub,Real.exp_half,Real.exp_sub,Real.exp_log (by positivity),
    Real.exp_log hi,Real.sqrt_div (by positivity)] at h
  refine h.trans ?_
  have hh := Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity)
  have ht : 1 ≤ 2*√((j:ℝ)+1)*(√((j:ℝ)+1)-√(j:ℝ)) := by
    nlinarith only [hh,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),
      sq_nonneg (√((j:ℝ)+1)-√(j:ℝ))]
  have hu := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg ((j:ℝ)+1))
  field_simp
  linear_combination 3 * hu + 6*(√((j:ℝ)+1)-√(j:ℝ))*hh

theorem leadPrice_range {m : Path} (hm : ∀ i, 2 ≤ m i) (D : ℝ) (i n : ℕ) :
    ∑ j ∈ Finset.range n, leadPrice m D (i,j) ≤ 6/√(m i)*√(n:ℝ) := by
  refine (Finset.sum_le_sum (fun j _ => leadPrice_sqrt hm D i j)).trans_eq ?_
  rw [←Finset.mul_sum]
  have h := Finset.sum_range_sub (fun j : ℕ => √(j:ℝ)) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] at h
  rw [h]

theorem leadPrice_layer {m : Path} (hm : ∀ i, 2 ≤ m i) (D : ℝ) (i n : ℕ) :
    ∑ j ∈ Finset.range n, leadPrice m D (i,j) ≤ 6*Real.exp (-D/2) := by
  have hi : 0 < m i := by linarith [hm i]
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; positivity
  | succ n ih =>
    by_cases h : D ≤ leadDistance m i n
    · have hh := Real.exp_le_exp.mpr (show -leadDistance m i n/2 ≤ -D/2 by linarith)
      rw [leadDistance,neg_sub,Real.exp_half,Real.exp_sub,Real.exp_log (by positivity),
        Real.exp_log hi,Real.sqrt_div (by positivity)] at hh
      refine (leadPrice_range hm D i (n+1)).trans ?_
      rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    have he : leadPrice m D (i,n) = 0 := by
      simp [leadPrice,flagCost,leadWeight,h]
    rwa [Finset.sum_range_succ,he,add_zero]

end KacChapterSeven
