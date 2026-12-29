import KacChapterSeven.StandardBackground

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def layerIndex (k : ℕ) := ⌊(scale k / rateConstant)^clockExponent⁻¹⌋₊

theorem clockExponent_pos : 0 < clockExponent := by linarith only [clockExponent_bounds.1]

theorem clockExponent_lt : clockExponent < 1 :=
  clockExponent_bounds.2.trans (by norm_num [fraction])

theorem layerIndex_growth : Tendsto layerIndex atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (inv_pos.mpr clockExponent_pos)).comp
    (scale_tendsto.atTop_div_const rateConstant_pos))

theorem layerIndex_bounds {k : ℕ} (hk : 1 ≤ layerIndex k) :
    rateConstant*(layerIndex k:ℝ)^clockExponent ≤ scale k ∧
    scale k ≤ 2*rateConstant*(layerIndex k:ℝ)^clockExponent := by
  let K := layerIndex k
  let t := scale k / rateConstant
  have hp := rateConstant_pos
  have ht : 0 < t := div_pos (zero_lt_one.trans_le (scale_one_le _)) hp
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h₁ : (K:ℝ) ≤ t^clockExponent⁻¹ := Nat.floor_le (by positivity)
  have h₂ : t^clockExponent⁻¹ ≤ 2*(K:ℝ) := by
    have hh : t^clockExponent⁻¹ < (K:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₃ := Real.rpow_le_rpow (by positivity) h₁ clockExponent_pos.le
  have h₄ := Real.rpow_le_rpow (by positivity) h₂ clockExponent_pos.le
  rw [Real.rpow_inv_rpow ht.le clockExponent_pos.ne'] at h₃ h₄
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
    (by norm_num) clockExponent_lt.le) (by positivity))
  exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hp).mp h₃,
    by unfold K at h₅; linarith only [(div_le_iff₀ hp).mp h₅]⟩

theorem layer_clock_weight {k : ℕ} (hk : 1 ≤ layerIndex k) :
    ClockWeight (layerIndex k) (layerClock k) := by
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have hK : (0:ℝ) < layerIndex k := by exact_mod_cast hk
  obtain ⟨h₁,h₂⟩ := layerIndex_bounds hk
  unfold ClockWeight layerClock
  rw [Real.rpow_neg hK.le]
  constructor
  · field_simp
    linarith only [h₂]
  · field_simp
    linarith only [h₁]

theorem layer_support_budget :
    ∀ᶠ k in atTop, 2*height k ≤ padScale (layerIndex (k+1))^4 := by
  have hg := layerIndex_growth.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hg.eventually (eventually_ge_atTop 1),
    (tendsto_log_natCast_atTop.comp hg).eventually
      (eventually_ge_atTop (max 1 (Real.log (2*rateConstant)))),
    (padScale_growth.comp hg).eventually (eventually_ge_atTop 2)] with k hk hl hA
  let K := layerIndex (k+1)
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hk)
  obtain ⟨ht,ht'⟩ := max_le_iff.mp (show max 1 (Real.log (2*rateConstant)) ≤ Real.log K from hl)
  have ha : 2 ≤ padScale K := hA
  have h₀ := rateConstant_pos
  have h₂ : height k ≤ 2*Real.log K := by
    have he : Real.exp (height k) ≤ 2*rateConstant*K :=
      (layerIndex_bounds (k:=k+1) hk).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le hK clockExponent_lt.le) (by positivity))
    have hv := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp,Real.log_mul (by positivity) (by positivity)] at hv
    linarith

  have h₁ : Real.log K ≤ padScale K ^ 2 := by
    let y := kacMainWindowStart 0.8 K
    have hy : 0 ≤ y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
    have hu : Real.log K ≤ y^2 := by
      unfold y kacMainWindowStart
      rw [sq,←Real.rpow_add (zero_lt_one.trans_le ht)]
      simpa using Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1:ℝ) ≤ 0.8+0.8)
    exact hu.trans (pow_le_pow_left₀ hy ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp y)) _)
  have h₃ : 4*padScale K^2 ≤ padScale K^4 := by
    rw [show 4=2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ha]) (by positivity)
  change _ ≤ padScale K^4
  linarith only [h₁,h₂,h₃]

end KacChapterSeven
