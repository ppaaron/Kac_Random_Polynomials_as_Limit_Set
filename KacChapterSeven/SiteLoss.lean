import KacChapterSeven.LocalTestGoal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def siteLoss (w τ : ℝ) (j a : ℕ) :=
  if j = a then (0:ℝ) else max 0 (Real.log (τ*w / |(j:ℝ)-a|))

def lossPremium (w τ : ℝ) (j a : ℕ) := Real.exp (1/2*siteLoss w τ j a)-1

theorem siteLoss_nonneg (w τ : ℝ) (j a : ℕ) : 0 ≤ siteLoss w τ j a := by
  unfold siteLoss
  split_ifs
  · exact le_rfl
  exact le_max_left _ _

theorem lossPremium_nonneg (w τ : ℝ) (j a : ℕ) : 0 ≤ lossPremium w τ j a :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (siteLoss_nonneg w τ j a)))

theorem lossPremium_le {w τ : ℝ} (hw : 0 < w) (ht : 0 < τ) (j a : ℕ) :
    lossPremium w τ j a ≤ √(τ*w) / √(|(j:ℝ)-a|) := by
  by_cases he : j = a
  · simp [lossPremium,siteLoss,he]
  have hd : 0 < |(j:ℝ)-a| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  rw [lossPremium,siteLoss,if_neg he]
  rcases le_total (Real.log (τ*w / |(j:ℝ)-a|)) 0 with h|h
  · rw [max_eq_left h,mul_zero,Real.exp_zero,sub_self]; positivity
  rw [max_eq_right h,one_div,inv_mul_eq_div,Real.exp_half,Real.exp_log (by positivity),
    Real.sqrt_div (by positivity)]
  linarith

theorem sum_sqrt_reciprocal (N : ℕ) :
    (∑ j ∈ Finset.range N, 1/√(j:ℝ)) ≤ 2*√(N:ℝ) := by
  have h (j : ℕ) : 1/√((j:ℝ)+1) ≤ 2*(√((j:ℝ)+1)-√(j:ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity),
      Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),sq_nonneg (√((j:ℝ)+1)-√(j:ℝ))]
  have hh := Finset.sum_le_sum (s:=Finset.range N) (fun i _ => h i)
  have hd := Finset.sum_range_sub (fun j : ℕ => √(j:ℝ)) N
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] at hd
  rw [←Finset.mul_sum,hd] at hh
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
    (f:=fun j : ℕ => 1/√(j:ℝ)) (fun _ _ _ => by positivity)).trans ?_
  simpa only [Finset.sum_range_succ',Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    Real.sqrt_zero,div_zero,add_zero] using hh

end KacChapterSeven
