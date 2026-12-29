import KacChapterSeven.PriorBackground

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem layer_quadratic :
    ∀ᶠ k in atTop, (normalizer+priorRemainder)/height k + (layerClock k)^2 ≤
      lossCoefficient*(layerIndex k:ℝ)^(-clockExponent*2) := by
  filter_upwards [layerIndex_growth.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually
      (eventually_ge_atTop 1))] with k hk h
  have hs := zero_lt_one.trans_le (scale_one_le k)
  have ht : scale k^2 ≤ height k := (one_le_div (by positivity)).mp h
  have hr := rateConstant_pos
  have hl := (layer_clock_weight hk).2
  have h₁ : (normalizer+priorRemainder)/height k ≤
      (normalizer+priorRemainder)/rateConstant^2*(layerClock k)^2 := by
    apply (div_le_div_of_nonneg_left (add_pos normalizer_pos priorRemainder_pos).le
      (pow_pos hs _) ht).trans_eq
    unfold layerClock
    field_simp
  rw [Real.rpow_mul (by positivity),Real.rpow_two]
  apply (add_le_add h₁ le_rfl).trans
  rw [←add_one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (layerClock_pos k).le hl _) lossCoefficient_pos.le

theorem layer_cut_loss {k : ℕ} (hk : 1 ≤ layerIndex k) :
    clockCut (layerClock k) (scale k) ≤ rateConstant^(-alpha) *
      (layerIndex k:ℝ)^(-clockExponent+clockExponent*(-alpha)) := by
  have hs := zero_lt_one.trans_le (scale_one_le k)
  have hr := rateConstant_pos
  have hK : (0:ℝ) < layerIndex k := by exact_mod_cast hk
  have hl : rateConstant*(layerIndex k:ℝ)^clockExponent ≤ 1+scale k :=
    (layerIndex_bounds hk).1.trans (le_add_of_nonneg_left zero_le_one)
  apply (mul_le_mul (layer_clock_weight hk).2
    (Real.rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.mpr alpha_pos.le))
    (by positivity) (by positivity)).trans_eq
  rw [Real.mul_rpow hr.le (by positivity),Real.rpow_add hK,
    Real.rpow_mul hK.le clockExponent (-alpha),mul_left_comm]

theorem layer_loss_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, 2*(layerIndex k:ℝ)*layerLoss k ≤ δ := by
  have hq : 1+ -clockExponent*2 < 0 := by norm_num [clockExponent,fraction]
  have hr : 1+(-clockExponent+clockExponent*(-alpha)) < 0 := by
    norm_num [clockExponent,fraction,alpha]
  filter_upwards [layer_quadratic,layerIndex_growth.eventually (eventually_ge_atTop 1),
    layerIndex_growth.eventually (pad_small hq (half_pos hd) 0 (2*lossCoefficient)),
    layerIndex_growth.eventually (pad_small hr (half_pos hd) 0 (2*rateConstant^(-alpha)))]
    with k h hk h₁ h₂
  have hK : (0:ℝ) < layerIndex k := by exact_mod_cast hk
  simp only [pow_zero,mul_one,Real.rpow_add hK,Real.rpow_one] at h₁ h₂
  unfold layerLoss
  apply (mul_le_mul_of_nonneg_left (add_le_add h (layer_cut_loss hk)) (by positivity)).trans
  rw [Real.rpow_add hK]
  linarith only [h₁,h₂]

end KacChapterSeven
