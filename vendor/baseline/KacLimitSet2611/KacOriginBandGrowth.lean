import KacLimitSet2611.KacMainWindowScales
import KacLimitSet2611.KacOriginGeometricBands

/-! The number of logarithmic bands, multiplied by a log-log height,
is negligible at the logarithmic root-count scale. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_log_shifted_three_atTop :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+3)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (3:ℝ) tendsto_natCast_atTop_atTop)

theorem tendsto_origin_band_loglog_budget {β : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) :
    Tendsto (fun x : ℝ => (x^β+1)*(Real.log x+1)/x) atTop (𝓝 0) := by
  let δ := (1-β)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hβδ : 0 < 1-(β+δ) := by unfold δ; linarith
  have hPow : Tendsto (fun x : ℝ => (4:ℝ)*x^(-(1-(β+δ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβδ).const_mul (4:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPow ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (mul_nonneg (by positivity) (by linarith only [Real.log_nonneg hx])) (zero_le_one.trans hx)
  · have hlog := (isLittleO_log_rpow_atTop hδ).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [eventually_ge_atTop (1:ℝ),hlog] with x hx hs
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hδ₀ : 1≤x^δ := Real.one_le_rpow hx hδ.le
    have hβ₀ : 1≤x^β := Real.one_le_rpow hx hβ.le
    have hL : Real.log x≤x^δ := by
      have h := (le_abs_self _).trans hs
      simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg hx₀.le _)] using h
    have hL₀ : 0≤Real.log x+1 := by linarith only [Real.log_nonneg hx]
    have h₁ : x^β+1≤2*x^β := by linarith
    have h₂ : Real.log x+1≤2*x^δ := by linarith
    calc
      _ ≤ ((2*x^β)*(2*x^δ))/x := div_le_div_of_nonneg_right
        (mul_le_mul h₁ h₂ hL₀ (by positivity)) hx₀.le
      _ = _ := by
        rw [show (2*x^β)*(2*x^δ)=(4:ℝ)*(x^β*x^δ) by ring,←Real.rpow_add hx₀,
          mul_div_assoc]
        have he : x^(β+δ)/x=x^(β+δ-1) := by
          nth_rw 2 [←Real.rpow_one x]
          exact (Real.rpow_sub hx₀ _ _).symm
        rw [he,show β+δ-1= -(1-(β+δ)) by ring]

theorem eventually_originLastBand_le_pow_log_shift {β : ℝ} (hβ : 0 < β)
    {g : ℝ} (hg : 1 < g) :
    ∀ᶠ n : ℕ in atTop,
      (originLastBand g (kacMainWindowStart β n):ℝ) ≤
        (2/Real.log g+1)*((Real.log ((n:ℝ)+3))^β+1) := by
  have hlog : 0 < Real.log g := Real.log_pos hg
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hL : 0 ≤ Real.log (n:ℝ) := Real.log_natCast_nonneg _
  have hL' : Real.log (n:ℝ)≤Real.log ((n:ℝ)+3) :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) (by linarith)
  let A := kacMainWindowStart β n
  let B := (Real.log ((n:ℝ)+3))^β
  have hA : 0 ≤ A := Real.rpow_nonneg hL _
  have hAB : A ≤ B := Real.rpow_le_rpow hL hL' hβ.le
  have hB : 0 ≤ B := hA.trans hAB
  have hs : (originLastBand g A:ℝ) ≤ 2*A/Real.log g+1 := by
    apply (Nat.ceil_lt_add_one ?_).le
    positivity
  calc
    _ ≤ _ := hs
    _ ≤ (2/Real.log g+1)*(B+1) := by
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (show 0≤(2:ℝ) by norm_num)) hlog.le
      have hp : 0≤2/Real.log g := by positivity
      rw [show (2/Real.log g+1)*(B+1)=2*B/Real.log g+(2/Real.log g)+B+1 by ring]
      linarith only [hh,hp,hB]

end KacLimitSet2611

