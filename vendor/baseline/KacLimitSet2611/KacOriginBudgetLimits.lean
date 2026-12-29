import KacLimitSet2611.KacOriginDegreeScales

/-! Products of the band cardinality and log-log height scales are
negligible relative to the logarithm of the degree. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem tendsto_originBand_loglog_factor_div_log
    {β g C : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hg : 1 < g)
    (y : ℕ → ℝ)
    (hy₀ : ∀ᶠ n : ℕ in atTop, 0≤y n)
    (hy : ∀ᶠ n : ℕ in atTop, y n≤C*(Real.log (Real.log ((n:ℝ)+3))+1)) :
    Tendsto (fun n : ℕ =>
      ((originLastBand g (kacMainWindowStart β n):ℝ)+1)*y n/Real.log ((n:ℝ)+3))
      atTop (𝓝 0) := by
  let D := 2/Real.log g+1
  have hD : 0 < D := by
    have h := Real.log_pos hg
    unfold D
    positivity
  have hT := ((tendsto_origin_band_loglog_budget hβ hβ₁).comp
    tendsto_log_shifted_three_atTop).const_mul ((D+1)*C)
  simp only [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
  · filter_upwards [hy₀,tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop 1)]
      with n hn hL
    exact div_nonneg (mul_nonneg (by positivity) hn) (zero_le_one.trans hL)
  · filter_upwards [hy₀,hy,eventually_originLastBand_le_pow_log_shift hβ hg,
      tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop 1)] with n hy₀' hy' hR hL
    let x := Real.log ((n:ℝ)+3)
    have hx : 0 < x := zero_lt_one.trans_le hL
    have hxlog : 0 ≤ Real.log x := Real.log_nonneg hL
    have hxpow : 0 ≤ x^β := Real.rpow_nonneg hx.le _
    have hR' : ((originLastBand g (kacMainWindowStart β n):ℝ)+1)≤(D+1)*(x^β+1) := by
      have h := add_le_add_left hR 1
      change ((originLastBand g (kacMainWindowStart β n):ℝ)+1)≤D*(x^β+1)+1 at h
      exact h.trans (by nlinarith only [hxpow])
    have hp := mul_le_mul hR' hy' hy₀' (by positivity)
    exact (div_le_div_of_nonneg_right hp hx.le).trans_eq (by
      change ((D+1)*(x^β+1))*(C*(Real.log x+1))/x=
        (D+1)*C*((x^β+1)*(Real.log x+1)/x)
      ring)

theorem eventually_originDegreeHeightFloor_le_loglog_bound {K H : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop, (originDegreeHeightFloor K H n:ℝ)≤
      (K+H+1)*(Real.log (Real.log ((n:ℝ)+3))+1) := by
  filter_upwards [tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop 1)] with n hx
  let x := Real.log ((n:ℝ)+3)
  have hlog : 0≤Real.log x := Real.log_nonneg hx
  have hh := (Nat.ceil_lt_add_one (add_nonneg hH (mul_nonneg hK hlog))).le
  change (originDegreeHeightFloor K H n:ℝ)≤(K+H+1)*(Real.log x+1)
  refine hh.trans ?_
  nlinarith only [hlog,mul_nonneg hH hlog,hK]

theorem tendsto_originBand_heightFloor_budget {β g K H : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hg : 1 < g) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    Tendsto (fun n : ℕ => ((originLastBand g (kacMainWindowStart β n):ℝ)+1)*
      (originDegreeHeightFloor K H n:ℝ)/Real.log ((n:ℝ)+3))
      atTop (𝓝 0) := by
  exact tendsto_originBand_loglog_factor_div_log hβ hβ₁ hg _
    (Eventually.of_forall (fun _ => Nat.cast_nonneg _))
    (eventually_originDegreeHeightFloor_le_loglog_bound hK hH)

theorem tendsto_originBand_log_target_budget {β g δ : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hg : 1 < g) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ((originLastBand g (kacMainWindowStart β n):ℝ)+1)*
      Real.log ((originDegreeHeightTarget δ n:ℝ)+1)/Real.log ((n:ℝ)+3))
      atTop (𝓝 0) := by
  let C := Real.log (δ+2)+1
  have hδ₂ : 1≤δ+2 := by linarith
  apply tendsto_originBand_loglog_factor_div_log (C:=C) hβ hβ₁ hg
  · exact Eventually.of_forall (fun _ => Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · filter_upwards [tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop 1)] with n hx
    let x := Real.log ((n:ℝ)+3)
    let T := originDegreeHeightTarget δ n
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have ht : (T:ℝ)≤δ*x+1 := (Nat.ceil_lt_add_one (mul_nonneg hδ.le hx₀.le)).le
    have ht' : (T:ℝ)+1≤(δ+2)*x := by nlinarith only [ht,hx]
    have hL := Real.log_le_log (show 0<(T:ℝ)+1 by positivity) ht'
    rw [Real.log_mul (zero_lt_one.trans_le hδ₂).ne' hx₀.ne'] at hL
    refine hL.trans ?_
    have hxlog := Real.log_nonneg hx
    have hδlog := Real.log_nonneg hδ₂
    change Real.log (δ+2)+Real.log x≤C*(Real.log x+1)
    unfold C
    nlinarith only [hxlog,hδlog,mul_nonneg hxlog hδlog]

end KacLimitSet2611

