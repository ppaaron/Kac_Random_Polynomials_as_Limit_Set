import KacLimitSet2611.GaussianFiniteCoreScales

/-! The growing lower edge of the main window and the scales used to
turn a logarithmic prefix bound into an exponentially small error. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacMainWindowStart (β : ℝ) (n : ℕ) : ℝ :=
  (Real.log (n:ℝ)) ^ β

theorem tendsto_kacMainWindowStart_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (kacMainWindowStart β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp tendsto_log_natCast_atTop

private theorem tendsto_log_rpow_ratio_zero {κ β : ℝ} (hκβ : κ < β) :
    Tendsto (fun n => kacMainWindowStart κ n / kacMainWindowStart β n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hκβ)).comp tendsto_log_natCast_atTop
  refine h.congr' ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with n hn
  change (Real.log (n:ℝ)) ^ (-(β-κ)) = _
  rw [neg_sub, Real.rpow_sub hn]
  rfl

theorem tendsto_kacMainWindowStart_div_log {β : ℝ} (hβ : β < 1) :
    Tendsto (fun n => kacMainWindowStart β n / Real.log (n:ℝ)) atTop (𝓝 0) := by
  simpa only [kacMainWindowStart, Real.rpow_one] using tendsto_log_rpow_ratio_zero hβ

theorem eventually_kacMainWindowStart_lt_coreEndpoint {β : ℝ} (hβ : β < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < kacMainWindowStart β n ∧
      kacMainWindowStart β n < gaussianFiniteCoreEndpoint n := by
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_kacMainWindowStart_div_log hβ).eventually
      (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num)),
    tendsto_gaussianFiniteCoreEndpoint_div_log.eventually
      (eventually_gt_nhds (show (1/4:ℝ) < 1/2 by norm_num))] with n hn ha hb
  exact ⟨Real.rpow_pos_of_pos hn _, (div_lt_div_iff_of_pos_right hn).mp (ha.trans hb)⟩

theorem eventually_log_mul_exp_neg_lt_mainWindow_error {β κ C : ℝ}
    (hβ : 0 < β) (hκβ : κ < β) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≥ kacMainWindowStart β n,
      C * Real.log ((n:ℝ)+3) * Real.exp (-t) < Real.exp (-kacMainWindowStart κ n) := by
  let K := 2*C+1
  have hK : 0 < K := by dsimp only [K]; linarith
  have hl := (isLittleO_log_rpow_atTop hβ).bound (show (0:ℝ) < 1/4 by norm_num)
  have hk := (tendsto_log_rpow_ratio_zero hκβ).eventually
    (eventually_le_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hconst := (tendsto_kacMainWindowStart_atTop hβ).eventually
    (eventually_ge_atTop (4 * Real.log K))
  filter_upwards [tendsto_log_natCast_atTop.eventually hl, hk, hconst, eventually_ge_atTop (3:ℕ)]
    with n hn hkn hcn h₃ t ht
  let L := Real.log (n:ℝ)
  have hn₃ : (3:ℝ) ≤ n := by exact_mod_cast h₃
  have hn₀ : (0:ℝ) < n := by linarith only [hn₃]
  have hL : 0 < L := Real.log_pos (by linarith only [hn₃])
  have ha : 0 < kacMainWindowStart β n := Real.rpow_pos_of_pos hL _
  have hs : Real.log ((n:ℝ)+3) ≤ 2*L := by
    have hb : (n:ℝ)+3 ≤ (n:ℝ)^2 := by
      nlinarith only [mul_nonneg hn₀.le (show 0 ≤ (n:ℝ)-3 by linarith),hn₃]
    have h := Real.log_le_log (show 0 < (n:ℝ)+3 by linarith only [hn₃]) hb
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog : Real.log L ≤ (1/4) * kacMainWindowStart β n := by
    change ‖Real.log L‖ ≤ _ * ‖kacMainWindowStart β n‖ at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha] at hn
    exact (le_abs_self _).trans hn
  have he : Real.log K + Real.log L - t < -kacMainWindowStart κ n := by
    have hk' := (div_le_iff₀ ha).mp hkn
    linarith only [hlog,hk',hcn,ht,ha]
  calc
    _ ≤ K * L * Real.exp (-t) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left hs hC).trans (by
        dsimp only [K]
        nlinarith only [hL])
    _ = Real.exp (Real.log K + Real.log L - t) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hK, Real.exp_log hL]
    _ < _ := Real.exp_lt_exp.mpr he

end KacLimitSet2611

