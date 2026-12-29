import KacChapterSeven.OutwardEstimates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem positivePart_constant (a : ℝ) :
    (ENNReal.ofReal (Real.exp (-2*a))).toReal = (Real.exp a ^ 2)⁻¹ := by
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul, Real.exp_neg, two_mul, Real.exp_add, sq]

theorem positivePart_square (a : ℝ) :
    (∫ x : ℝ, x^2 ∂positivePart a) = Real.exp a / 3 := by
  rw [positivePart, integral_smul_measure, positivePart_constant, smul_eq_mul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (Real.exp_pos _).le,
    integral_pow]
  have := Real.exp_pos a
  norm_num
  field_simp

theorem positivePart_weight_bound {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, weight x ∂positivePart a) ≤ 2 := by
  have h := Real.one_le_exp ha
  rw [positivePart, integral_smul_measure, positivePart_constant, smul_eq_mul]
  have hi : Integrable weight (volume.restrict (Ioo 0 (Real.exp a))) :=
    (weight_integrable_interval _ _).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  calc
    _ ≤ (Real.exp a ^ 2)⁻¹ * (∫ _ : ℝ in Ioo 0 (Real.exp a), 1 + Real.exp a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply setIntegral_mono_on hi (integrable_const _) measurableSet_Ioo
      intro x hx
      rw [weight, abs_of_pos hx.1]
      exact add_le_add le_rfl hx.2.le
    _ ≤ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left (Real.exp_pos _).le,
        smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
      nlinarith

theorem symmetric_weight_integrable (a : ℝ) : Integrable weight (symmetricPart a) :=
  (weight_integrable_interval _ _).mono_measure (symPart_le _)

theorem positive_weight_integrable (a : ℝ) : Integrable weight (positivePart a) :=
  ((weight_integrable_interval 0 (Real.exp a)).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).smul_measure ENNReal.ofReal_ne_top

theorem layer_weight_integrable (k : ℕ) : Integrable weight (outwardLayer k) :=
  ((symmetric_weight_integrable _).add_measure
    (positive_weight_integrable _)).smul_measure ENNReal.ofReal_ne_top

theorem layer_weight_upper (k : ℕ) :
    (∫ x, weight x ∂outwardLayer k) ≤
      4*(1/(2:ℝ))^k + 2*((2:ℝ)^(-alpha))^k := by
  have ha : 0 < scale k := zero_lt_one.trans_le (scale_one_le k)
  rw [outwardLayer, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_add_measure (symmetric_weight_integrable _) (positive_weight_integrable _)]
  have he : ((2:ℝ)^(-alpha))^k = ((2:ℝ)^k)^(-alpha) := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
  have hscale : (2:ℝ)^k * 2^k ≤ scale k := by
    rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num]
    exact scale_geometric k
  have h1 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  rw [he, inv_mul_le_iff₀ ha, div_pow, one_pow]
  have hb : 2*(2:ℝ)^k + 2 ≤ scale k * (4*(1/2^k)) := by
    rw [← mul_assoc, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith only [symmetric_weight_bound ha.le (show 0 < (2:ℝ)^k by positivity),
    positivePart_weight_bound ha.le, hb]

theorem raw_weight_integrable : Integrable weight rawOutward := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left 4
  have ht := (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (neg_lt_zero.mpr alpha_pos))).mul_left 2
  apply integrable_sum_measure layer_weight_integrable
  apply (hs.add ht).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro k
  simpa only [Real.norm_eq_abs, abs_of_nonneg (weight_nn _)] using layer_weight_upper k

theorem raw_finite : IsFiniteMeasure rawOutward := by
  have h : Integrable (fun _ : ℝ => (1:ℝ)) rawOutward :=
    raw_weight_integrable.mono' (by fun_prop) (ae_of_all _ fun x => by simp [weight])
  exact (integrable_const_iff.mp h).resolve_left one_ne_zero

theorem raw_first : Integrable (fun x : ℝ => x) rawOutward :=
  raw_weight_integrable.mono' (by fun_prop) (ae_of_all _ fun x => by simp [weight])

end KacChapterSeven
