import KacChapterSeven.OutwardLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def decay : ℝ := (2:ℝ)^(-alpha)

theorem decay_range : 1/2 ≤ decay ∧ decay < 1 := by
  have h : (1:ℝ)/2 = (2:ℝ)^(-(1:ℝ)) := by norm_num
  refine ⟨?_, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr alpha_pos)⟩
  rw [h]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [alpha])

theorem scale_step (k : ℕ) : 4 * scale k ≤ scale (k+1) := by
  have hp := (zero_lt_one.trans_le (scale_one_le k)).le
  rw [scale]
  nlinarith only [exp_ge_quadratic hp,exp_ge_quadratic (Real.exp_pos (scale k)).le,
    sq_nonneg (scale k - 1),sq_nonneg (Real.exp (scale k) - 2)]

theorem scale_strict : StrictMono scale :=
  strictMono_nat_of_lt_succ fun k => by linarith [scale_step k,scale_one_le k]

theorem scale_gap {k : ℕ} (hk : 16000 ≤ scale k) (i : ℕ) :
    (2^i * Real.exp (4000 * scale k))^2 ≤ scale (i+(k+1)) := by
  induction i with
  | zero =>
    simp only [zero_add,pow_zero,one_mul,sq,← Real.exp_add]
    rw [scale]
    apply Real.exp_le_exp.mpr
    nlinarith only [hk, exp_ge_quadratic (by linarith : 0 ≤ scale k)]
  | succ i ih =>
    rw [Nat.succ_add,pow_succ (2:ℝ) i]
    apply le_trans _ (scale_step _)
    linarith only [ih]

theorem layer_weight_decay {k : ℕ} (hk : 16000 ≤ scale k) (i : ℕ) :
    (∫ x, weight x ∂outwardLayer (i+(k+1))) ≤ 6 * decay^i / scale k := by
  let a := scale (i+(k+1))
  let b := 2^i * Real.exp (4000 * scale k)
  have h₁ : 0 < scale k := by linarith
  have ha : 0 < a := zero_lt_one.trans_le (scale_one_le _)
  have hb : 0 < b := by unfold b; positivity
  have hh : b^2 ≤ a := scale_gap hk i
  have ht : b^(-alpha) ≤ decay^i / scale k := by
    unfold b
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.exp_mul,
      show 4000 * scale k * -alpha = -scale k by unfold alpha; ring,
      Real.exp_neg,← Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),
      Real.rpow_mul_natCast (by norm_num),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ h₁ (by linarith [Real.add_one_le_exp (scale k)])) (by positivity)
  have hb' : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (by positivity))
  have hle : 1/b ≤ decay^i / scale k := by
    rw [one_div,← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hb' (by norm_num [alpha])).trans ht
  have hh' : b ≤ a * (decay^i / scale k) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hle ha.le)
    rw [mul_one_div, le_div_iff₀ hb,← sq]
    exact hh
  rw [outwardLayer, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_add_measure (symmetric_weight_integrable _) (positive_weight_integrable _),
    inv_mul_le_iff₀ ha]
  change (∫ x, weight x ∂symmetricPart a) + (∫ x, weight x ∂positivePart a) ≤ _
  rw [mul_div_assoc]
  change _ ≤ a * _
  linarith only [hb',hh',mul_le_mul_of_nonneg_left ht ha.le,
    symmetric_weight_bound ha.le hb,positivePart_weight_bound ha.le]

end KacChapterSeven
