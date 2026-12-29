import KacChapterSeven.TaperedSample

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem horizon_compare {n : ℕ} (hn : 2 ≤ n) :
    Real.log n ≤ logHorizon n ∧ logHorizon n ≤ 2*Real.log n := by
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  constructor
  · exact Real.log_le_log hp (by linarith)
  · rw [show (2:ℝ)*Real.log n = Real.log ((n:ℝ)^2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)

theorem horizon_log_power (j : ℕ) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * Real.log (logHorizon n)^j ≤ ε * Real.log n := by
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
    horizon_growth).const_mul A
  simp only [Function.comp_def,one_mul,add_zero,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos he)),eventually_ge_atTop 2] with n hn h
  rw [← mul_div_assoc,div_le_iff₀ (horizon_pos _)] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left (horizon_compare h).2 he.le]

theorem sampleCount_limit (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ((sampleCount (logHorizon n ^ R):ℝ))^2 ≤ ε * Real.log n := by
  filter_upwards [horizon_log_power 2 ((32*(R:ℝ)+1)^2) he,
    (Real.tendsto_log_atTop.comp horizon_growth).eventually (eventually_ge_atTop 1)] with n hn hv
  let T := logHorizon n
  have ht : 1 ≤ Real.log T := hv
  have hh : (sampleCount (T^R):ℝ) ≤ (32*(R:ℝ)+1) * Real.log T := by
    rw [sampleCount,Real.log_pow]
    have hu : 0 ≤ Real.log T := zero_le_one.trans ht
    linarith only [ht,Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*((R:ℝ)*Real.log T))]
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
  rw [mul_pow]
  exact hn

theorem sampleLoss_limit {R : ℕ} (hr : 2 ≤ R) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, outP.real (smallSamples n (logHorizon n ^ R)) ≤ δ := by
  filter_upwards [sampleCount_limit R (ε := δ/2) (by positivity),eventually_ge_atTop 2,
    horizon_growth.eventually (eventually_gt_atTop 1)] with n hn h ht
  let A := logHorizon n ^ R
  have hp : 1 < A := one_lt_pow₀ ht (by omega)
  have h₁ : Real.log n ≤ A := (horizon_compare h).1.trans (by
    simpa using (pow_le_pow_right₀ ht.le (by omega : 1 ≤ R)))
  have h₂ : 1 ≤ (sampleCount A:ℝ) := by
    have hJ : 0 < sampleCount A := Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos hp))
    exact_mod_cast hJ
  apply (smallSamples_bound n hp).trans
  rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans hp)]
  change (sampleCount A:ℝ)^2 ≤ _ at hn
  nlinarith only [hn,h₂,mul_le_mul_of_nonneg_left h₁ hd.le,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (sampleCount A))]

end KacChapterSeven
