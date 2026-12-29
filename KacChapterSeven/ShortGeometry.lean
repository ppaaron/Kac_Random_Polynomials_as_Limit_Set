import KacChapterSeven.BackgroundSelection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem powerCount_log {r : ℝ} (hr : 0 < r) :
    Tendsto (fun K : ℕ => Real.log (powerCount r K) / Real.log K) atTop (𝓝 r) := by
  have hu := (shortLength_limit hr).div
    (tendsto_gaussianBlockWindow_div_log.comp (powerCount_growth hr)) one_ne_zero
  rw [div_one] at hu
  apply hu.congr'
  filter_upwards [(shortLength_growth hr).eventually (eventually_gt_atTop 0)] with K hk
  dsimp only [Pi.div_apply,Function.comp_apply,shortLength] at *
  rw [div_div_div_comm,div_self hk.ne',one_div,inv_div]

theorem short_before_cut {q r : ℝ} (hq : 0 < q) (hr : q < r) :
    ∀ᶠ K in atTop, shortEnd q K ≤ gaussianFiniteCoreEndpoint (powerCount r K) := by
  have hp := hq.trans hr
  have hl := (shortLength_limit hq).div_const 2
  have hu := (tendsto_gaussianFiniteCoreEndpoint_div_log.comp (powerCount_growth hp)).mul
    (powerCount_log hp)
  filter_upwards [hl.eventually (gt_mem_nhds (show q/2 < (q+r)/4 by linarith)),
    hu.eventually (lt_mem_nhds (show (q+r)/4 < 1/2*r by linarith)),
    (powerCount_growth hp).eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with K h₁ h₂ hk hk'
  have h := h₁.trans h₂
  dsimp only [Pi.mul_apply,Pi.div_apply,Function.comp_apply] at h
  rw [←mul_div_assoc,div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hk)).ne',div_right_comm] at h
  exact ((div_lt_div_iff_of_pos_right (Real.log_pos (by exact_mod_cast hk'))).mp h).le

theorem log_window {n K : ℕ} (hk : 2 ≤ K) (hn : K ≤ n) (hu : n < 2*K) :
    Real.log K ≤ Real.log n ∧ Real.log n ≤ 2*Real.log K := by
  have h' : (n:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast (show n ≤ K^2 by nlinarith)
  have hn' : 0 < n := by omega
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  exact ⟨Real.log_le_log (by positivity) (Nat.cast_le.mpr hn),by simpa using hl⟩

theorem short_geometry {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∀ᶠ K in atTop, ∀ n : ℕ, K ≤ n → n < 2*K →
      shortEnd q K ∈ Icc (shortStart n) (gaussianFiniteCoreEndpoint n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_kacMainWindowStart_div_log (show (0.95:ℝ)<1 by norm_num)).eventually
      (ge_mem_nhds (show 0 < q/8 by positivity))).and
      (tendsto_gaussianFiniteCoreEndpoint_div_log.eventually
        (le_mem_nhds (show (1+q)/4 < 1/2 by linarith))))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,
    (shortLength_limit hq).eventually (le_mem_nhds (by linarith : q/2 < q)),
    (shortLength_limit hq).eventually (ge_mem_nhds (by linarith : q < (1+q)/2))]
    with K hn hk h₁ h₂ n h₃ h₄
  obtain ⟨ha,hb⟩ := hN n (hn.trans h₃)
  have hp : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  have hl := log_window hk h₃ h₄
  have hp' := hp.trans_le hl.1
  rw [le_div_iff₀ hp] at h₁
  rw [div_le_iff₀ hp] at h₂
  rw [div_le_iff₀ hp'] at ha
  rw [le_div_iff₀ hp'] at hb
  unfold shortEnd shortStart
  exact ⟨by linarith only [ha,h₁,mul_le_mul_of_nonneg_left hl.2 hq.le],
    by linarith only [hb,h₂,mul_le_mul_of_nonneg_left hl.1 (show 0 ≤ 1+q by positivity)]⟩

end KacChapterSeven
