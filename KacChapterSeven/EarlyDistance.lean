import KacChapterSeven.FlagCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def leadDistance (m : Path) (i j : ℕ) := Real.log (m i) - Real.log ((j:ℝ)+1)

def leadWeight (m : Path) (D : ℝ) (p : ℕ × ℕ) :=
  if D ≤ leadDistance m p.1 p.2 then 1+leadDistance m p.1 p.2 else 0

def leadPrice (m : Path) (D : ℝ) (p : ℕ × ℕ) :=
  flagCost (1/2) (fun i => m i.1) (leadWeight m D) p

theorem leadDistance_growth {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i j k : ℕ) :
    leadDistance m i j + k*2 ≤ leadDistance m (i+k) j := by
  have h : (0:ℝ) < m i := by linarith only [all_scales hp (by linarith) i]
  have h₁ := Real.log_le_log (by positivity) (mark_scale_later hp hL i k)
  rw [Real.log_mul h.ne' (by positivity),Real.log_pow] at h₁
  have h₂ : 2 ≤ Real.log 60 := by
    rw [Real.le_log_iff_exp_le (by norm_num),show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  unfold leadDistance
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)]

theorem leadPrice_bound {m : Path} (hm : ∀ i, 2 ≤ m i) (D : ℝ) (i j : ℕ) :
    leadPrice m D (i,j) ≤ 3/((j:ℝ)+1)*Real.exp (-(leadDistance m i j)/2) := by
  have hi : 0 < m i := by linarith only [hm i]
  have ht : Real.exp (1/2) ≤ 3 := (Real.exp_le_exp.mpr
    (by norm_num : (1:ℝ)/2 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  simp only [leadPrice,flagCost,leadWeight]
  split
  · apply (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity : 0 ≤ 1/m i)).trans
    rw [show 1/2*(1+leadDistance m i j) =
      1/2+leadDistance m i j+(-(leadDistance m i j)/2) by ring,
      Real.exp_add,Real.exp_add (1/2),←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [leadDistance,Real.exp_sub,Real.exp_log hi,Real.exp_log (by positivity)]
    field_simp
    exact ht
  · rw [mul_zero,Real.exp_zero,sub_self,mul_zero]
    positivity

theorem leadPrice_sum {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (D : ℝ) (j N : ℕ) :
    ∑ i ∈ Finset.range N, leadPrice m D (i,j) ≤
      6*Real.exp (-D/2)*(1/((j:ℝ)+1)) := by
  let F := (Finset.range N).filter (fun i => D ≤ leadDistance m i j)
  have h₁ : (∑ i ∈ Finset.range N, leadPrice m D (i,j)) = ∑ i ∈ F, leadPrice m D (i,j) := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hne
    have h : ¬D ≤ leadDistance m i j := fun h => hne (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [leadPrice,flagCost,leadWeight,h]
  rw [h₁]
  by_cases hf : F.Nonempty
  · let r := F.min' hf
    have hr : D ≤ leadDistance m r j := (Finset.mem_filter.mp (F.min'_mem hf)).2
    let a := 3/((j:ℝ)+1)*Real.exp (-D/2)
    have ha : 0 ≤ a := by unfold a; positivity
    have hl (i : ℕ) (hi : i ∈ F) : leadPrice m D (i,j) ≤ a*(1/2)^(i-r) := by
      have hri : r ≤ i := F.min'_le _ hi
      have h := leadDistance_growth hp hL r j (i-r)
      rw [Nat.add_sub_of_le hri] at h
      have ht : Real.exp (-(leadDistance m i j)/2) ≤ Real.exp (-D/2)*(1/2)^(i-r) := by
        apply le_trans (Real.exp_le_exp.mpr (show -(leadDistance m i j)/2 ≤
          -D/2+↑(i-r:ℕ)*(-1) by linarith only [h,hr]))
        rw [Real.exp_add,Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
          (by rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9]) _) (Real.exp_pos _).le
      apply (leadPrice_bound (all_scales hp (by linarith)) _ _ _).trans
      unfold a
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hu : F ⊆ Finset.Ico r N := fun i hi => Finset.mem_Ico.mpr
      ⟨F.min'_le _ hi,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
    apply (Finset.sum_le_sum hl).trans
    apply (Finset.sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => by positivity)).trans
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left,←Finset.mul_sum]
    have hv : (∑ i ∈ Finset.range (N-r), (1/2:ℝ)^i) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
      linarith only [show 0 ≤ (1/2:ℝ)^(N-r) by positivity]
    exact (mul_le_mul_of_nonneg_left hv ha).trans_eq (by unfold a; ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf,Finset.sum_empty]
    positivity

end KacChapterSeven
