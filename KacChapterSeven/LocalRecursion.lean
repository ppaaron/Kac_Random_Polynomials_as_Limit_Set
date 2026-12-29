import KacChapterSeven.ClusterRowBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem q_le : Real.exp 4.1 ≤ 243 := by
  have h := Real.exp_le_exp.mpr (show (4.1:ℝ) ≤ ↑(5:ℕ)*1 by norm_num)
  rw [Real.exp_nat_mul] at h
  exact h.trans ((pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 5).trans (by norm_num))

theorem large_ratio {L : ℝ} (hL : 30 ≤ L) : 10000 ≤ Real.exp L := by
  have h := Real.exp_le_exp.mpr (show ↑(14:ℕ)*(1:ℝ) ≤ L by push_cast; linarith)
  rw [Real.exp_nat_mul] at h
  exact le_trans (by norm_num : (10000:ℝ) ≤ 2^14) ((pow_le_pow_left₀ (by norm_num)
    (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 14).trans h)

theorem truncatedMean_succ (m b : Path) (r : ℕ) :
    truncatedMean m b (r+1) = truncatedMean m b r + 3/2*(b r/m r) := by
  rw [truncatedMean,Finset.sum_range_succ,mul_add,truncatedMean]

theorem consecutive_scale {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    {k i : ℕ} (hl : firstLayer k ≤ i) (hu : i < firstLayer k+(k+1)) :
    m (i+1) = m i*Real.exp 4.1 := by
  have h := (hp.2 k).1 (i-firstLayer k) (by omega)
  have h' := (hp.2 k).1 (i-firstLayer k+1) (by omega)
  rw [← Nat.add_assoc,Nat.add_sub_of_le hl,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
    Real.exp_add,←mul_assoc] at h'
  rw [Nat.add_sub_of_le hl] at h
  rw [h',h]

theorem consecutive_amplitude {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    {k i : ℕ} (hl : firstLayer k ≤ i) (hu : i+1 < firstLayer k+(k+1)) :
    |b (i+1)| = |b i| * Real.exp L := by
  have h := (hp.2 k).2.2.1 (i-firstLayer k) (by omega)
  have h' := (hp.2 k).2.2.1 (i-firstLayer k+1) (by omega)
  rw [← Nat.add_assoc,Nat.add_sub_of_le hl,pow_succ] at h'
  rw [Nat.add_sub_of_le hl] at h
  rw [show b (i+1) = b i*(-Real.exp L) by rw [h',h]; ring,
    abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]

theorem ordinary_drift {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (k : ℕ) {j : ℕ} (hj : j < k+1) :
    |truncatedMean m b (firstLayer k+j)| ≤ 1/2*(|b (firstLayer k+j)| / m (firstLayer k+j)) := by
  have hm := all_scales hp (by linarith)
  induction j with
  | zero =>
    rw [Nat.add_zero,truncatedMean_zero hp hm,abs_zero]
    have : 0 < m (firstLayer k) := by linarith [hm (firstLayer k)]
    positivity
  | succ j ih =>
    let i := firstLayer k+j
    have hi : 0 < m i := by linarith [hm i]
    have hu := ih (by omega)
    change |truncatedMean m b (i+1)| ≤ 1/2*(|b (i+1)| / m (i+1))
    rw [truncatedMean_succ,consecutive_scale hp (Nat.le_add_right _ _) (by omega),
      consecutive_amplitude hp (Nat.le_add_right _ _) (by omega)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),abs_div,abs_of_pos hi]
    apply (add_le_add_left hu _).trans
    change 1/2*(|b i|/m i)+3/2*(|b i|/m i) ≤ 1/2*(|b i| * Real.exp L/(m i*Real.exp 4.1))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (show 4*Real.exp 4.1 ≤ Real.exp L by
      linarith [q_le,large_ratio hL]) (abs_nonneg (b i))]

end KacChapterSeven
