import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem small_exp_cert {x a b : ℝ} (k : ℕ) (y : ℝ)
    (he : x = (k:ℝ) + y) (hl : 0 ≤ y) (hu : y ≤ 1)
    (ha : a ≤ 2.7182818283^k * ∑ i ∈ Finset.range 11, y^i/(i.factorial:ℝ))
    (hb : 2.7182818286^k * ((∑ i ∈ Finset.range 11, y^i/(i.factorial:ℝ)) +
      y^11 * ((11:ℝ)+1)/(((11:ℕ).factorial:ℝ) * (11:ℝ))) ≤ b) :
    a ≤ Real.exp x ∧ Real.exp x ≤ b := by
  rw [he,Real.exp_add, show Real.exp (k:ℝ) = Real.exp 1 ^ k by rw [← Real.exp_nat_mul,mul_one]]
  constructor
  · exact ha.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k)
      (Real.sum_le_exp_of_nonneg hl 11) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  · have h := Real.exp_bound' hl hu (by decide : 0 < 11)
    push_cast at h
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le k)
      h (Real.exp_pos _).le (by positivity)).trans hb

theorem exp_cert_0 : 105.636 ≤ Real.exp 4.66 ∧ Real.exp 4.66 ≤ 105.637 := by
  apply small_exp_cert 4 0.66 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_cert_1 : 111.49725 ≤ Real.exp 4.714 ∧ Real.exp 4.714 ≤ 111.49727 := by
  apply small_exp_cert 4 0.714 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_cert_2 : 112.16824 ≤ Real.exp 4.72 ∧ Real.exp 4.72 ≤ 112.16827 := by
  apply small_exp_cert 4 0.72 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_cert_3 : 209.2647 ≤ Real.exp 5.3436 ∧ Real.exp 5.3436 ≤ 209.265 := by
  apply small_exp_cert 5 0.3436 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_cert_4 : 220.99011 ≤ Real.exp 5.398118 ∧ Real.exp 5.398118 ≤ 220.99013 := by
  apply small_exp_cert 5 0.398118 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_cert_5 : 222.33182 ≤ Real.exp 5.404171 ∧ Real.exp 5.404171 ≤ 222.33185 := by
  apply small_exp_cert 5 0.404171 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_cert_6 : 222.3382 ≤ Real.exp 5.4042 ∧ Real.exp 5.4042 ≤ 222.3383 := by
  apply small_exp_cert 5 0.4042 <;> norm_num [Finset.sum_range_succ,Nat.factorial]

end KacChapterSeven
