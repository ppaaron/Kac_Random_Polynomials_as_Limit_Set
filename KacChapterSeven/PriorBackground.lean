import KacChapterSeven.LayerIndex

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem layer_mean_budget :
    ∀ᶠ k in atTop, meanError/scale k ≤ (layerIndex k:ℝ)^(-(3/4):ℝ) := by
  have h : 0 < clockExponent-3/4 := by linarith only [clockExponent_bounds.1]
  filter_upwards [layerIndex_growth.eventually (eventually_ge_atTop 1),
    layerIndex_growth.eventually (nat_power_large h (meanError/rateConstant))] with k hk hh
  have hK : (0:ℝ) < layerIndex k := by exact_mod_cast hk
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have h' := (div_le_iff₀ rateConstant_pos).mp hh
  rw [div_le_iff₀ ha]
  apply h'.trans
  rw [sub_eq_add_neg,Real.rpow_add hK]
  linarith only [mul_le_mul_of_nonneg_left (layerIndex_bounds hk).1
    (by positivity : 0 ≤ (layerIndex k:ℝ)^(-(3/4):ℝ))]

theorem layer_background : ∀ᶠ k in atTop, BackgroundLaw (layerIndex (k+1)) shift (priorLaw (k+1)) := by
  have ht := tendsto_add_atTop_nat 1
  have hg := layerIndex_growth.comp ht
  filter_upwards [ht.eventually prior_half,ht.eventually (scale_tendsto.eventually
    (eventually_ge_atTop 16000)),ht.eventually layer_mean_budget,
    hg.eventually pad_horizon,hg.eventually (eventually_ge_atTop 1),
    height_tendsto.eventually (eventually_ge_atTop (|shift|+1)),layer_support_budget,
    prior_square_large (2+2*(|shift|+1)^2)] with k hp ha hb hl hk hh hy hs
  have h : 1/2 ≤ priorMass (k+1) := hp
  letI := prior_prob (by linarith : 0 < priorMass (k+1))
  exact standard_background hk (le_trans (mul_le_mul_of_nonneg_left hh (by norm_num)) hy) hl.2.1
    ((prior_support k).mono (fun y h => (mul_le_mul_of_nonneg_left h (by norm_num)).trans hy))
    hs ((prior_mean_bound ha h).trans hb)

def lossCoefficient := (normalizer+priorRemainder)/rateConstant^2 + 1

theorem lossCoefficient_pos : 0 < lossCoefficient :=
  add_pos (div_pos (add_pos normalizer_pos priorRemainder_pos) (pow_pos rateConstant_pos _))
    zero_lt_one

def layerLoss (k : ℕ) := (normalizer+priorRemainder)/height k + (layerClock k)^2 +
    clockCut (layerClock k) (scale k)

theorem layer_shared :
    ∀ᶠ k in atTop, SharedMass (simulated (layerClock k) shift (priorLaw k)) outwardLaw
      (layerLoss k) := by
  filter_upwards [prior_half,scale_tendsto.eventually
    (eventually_ge_atTop (max 16000 rateConstant))] with k hk ha
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  have h : 0 < priorMass k := by linarith
  have hs := zero_lt_one.trans_le (scale_one_le k)
  letI := prior_prob h
  apply shared_simulation (layerClock_pos k) ((div_le_one hs).mpr h₂) hs.le
    (div_pos (add_pos normalizer_pos priorRemainder_pos) (height_pos k)).le h.le (prior_mass_lower h₁)
  rw [priorLaw_eq h]
  exact prior_plus_mark k

end KacChapterSeven
