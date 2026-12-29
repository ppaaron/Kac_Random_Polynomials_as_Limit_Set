import KacChapterSeven.TaperBall

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem weighted_first_prefix {x : Path} {H : ℝ} {m : ℕ}
    (h : ∀ j ≤ m, |∑ i ∈ Finset.range j, x i| ≤ H) :
    |∑ i ∈ Finset.range m, (i:ℝ)*x i| ≤ 2*m*H := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  cases m with
  | zero => simp
  | succ m =>
    have he := Finset.sum_range_by_parts (fun i : ℕ => (i:ℝ)) x (m+1)
    simp only [smul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
      one_mul] at he
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h _ le_rfl) (Nat.cast_nonneg _))
      (Finset.abs_sum_le_sum_abs _ _))
    have hv := Finset.sum_le_sum (s := Finset.range m)
      (fun j hj => h (j+1) (by have := Finset.mem_range.mp hj; omega))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hv
    push_cast
    linarith only [hH,hv]

theorem taper_approx {x : Path} {H : ℝ} {m : ℕ}
    (h : ∀ j ≤ m, |∑ i ∈ Finset.range j, (-1:ℝ)^i * x i| ≤ H) (n : ℕ) :
    |(∑ i ∈ Finset.range m, tapered n x i) -
      ∑ i ∈ Finset.range m, (-1:ℝ)^i*x i| ≤ 2*m*H/n := by
  have he (j : ℕ) : tapered n x j = (-1:ℝ)^j * x j - (j:ℝ) * ((-1:ℝ)^j*x j)/n := by
    unfold tapered
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (weighted_first_prefix
    (x := fun i => (-1:ℝ)^i * x i) h) (Nat.cast_nonneg _)

theorem tapered_partial {x : Path} {H : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∀ j ≤ n, |∑ i ∈ Finset.range j, (-1:ℝ)^i * x i| ≤ H) :
    ∀ j ≤ n+1, |∑ i ∈ Finset.range j, tapered n x i| ≤ 3*H := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  have hq (j : ℕ) (hj : j ≤ n) : |∑ i ∈ Finset.range j, tapered n x i| ≤ 3*H := by
    have hv := (taper_approx (x := x) (m := j) (fun i hi => h i (hi.trans hj)) n)
    have hu : 2*(j:ℝ)*H/n ≤ 2*H := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hj) hH]
    have hw := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range j, tapered n x i)
      (∑ i ∈ Finset.range j, (-1:ℝ)^i*x i)
    linarith only [hw,hv,hu,h j hj]
  intro j hj
  rcases hj.eq_or_lt with rfl|hl
  · rw [Finset.sum_range_succ,show tapered n x n = 0 by
      simp [tapered,div_self (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)],add_zero]
    exact hq _ le_rfl
  · exact hq j (Nat.le_of_lt_succ hl)

theorem alternating_sum_le (j : ℕ) :
    |∑ i ∈ Finset.range j, (-1:ℝ)^i| ≤ 1 := by
  rw [geom_sum_eq (by norm_num : (-1:ℝ) ≠ 1),abs_div]
  have h := abs_sub ((-1:ℝ)^j) 1
  rw [abs_pow,abs_neg,abs_one,one_pow] at h
  norm_num
  linarith

end KacChapterSeven
