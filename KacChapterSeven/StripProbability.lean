import KacChapterSeven.StripGrowth

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem alternating_tends {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, gaussianCoefficientMeasure.real (alternatingLoss (logHorizon n) n) ≤ δ := by
  have ht := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp horizon_growth).atTop_div_const
    (show (0:ℝ)<8 by norm_num)
  have hu := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul 4
  simp only [Function.comp_def,mul_zero] at hu
  filter_upwards [hu.eventually (ge_mem_nhds hd),horizon_growth.eventually (eventually_ge_atTop 4)]
    with n h hn
  apply (alternating_loss_bound n hn).trans
  rwa [neg_div]

theorem strip_tends {r : ℕ} (hr : 2 ≤ r) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, let A := logHorizon n^r
      10*logHorizon n ≤ A ∧ Real.exp 4 ≤ A ∧ A ≤ n ∧
      gaussianCoefficientMeasure.real (stripLoss A n) ≤ δ ∧
      ((sampleCount A:ℝ)+1)*sampleCount A ≤ ε*Real.log n := by
  filter_upwards [sampleCount_limit r (ε := δ/64) (by positivity),sampleCount_limit r (half_pos he),
    horizon_sqrt r 1,horizon_growth.eventually (eventually_ge_atTop 10),
    horizon_growth.eventually (eventually_ge_atTop (Real.exp 4)),eventually_ge_atTop 2]
    with n hl hj hn ht hx h
  let A := logHorizon n^r
  have ht₁ : 1 < logHorizon n := by linarith only [ht]
  have hp : 1 < A := one_lt_pow₀ ht₁ (by omega)
  have hT : 10*logHorizon n ≤ A := by
    apply (mul_le_mul_of_nonneg_right ht (horizon_pos n).le).trans
    rw [←sq]
    exact pow_le_pow_right₀ ht₁.le hr
  have hT' : logHorizon n ≤ A := by linarith only [hT,ht]
  have hn' : A ≤ (n:ℝ) := by
    rw [one_mul] at hn
    exact hn.trans (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
      nlinarith only [show (2:ℝ) ≤ n by exact_mod_cast h]⟩)
  have hJ : 1 ≤ (sampleCount A:ℝ) := by
    have hJ : 0 < sampleCount A := Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos hp))
    exact_mod_cast hJ
  have hu : ((sampleCount A:ℝ)+1)*sampleCount A ≤ 2*(sampleCount A:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (sampleCount A) : (0:ℝ) ≤ _)]
  refine ⟨hT,hx.trans hT',hn',?_,by linarith only [hu,hj]⟩
  apply (stripLoss_bound (by omega : 0 < n) hp.le hn').trans
  have ha := zero_lt_one.trans hp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hb : Real.log n ≤ A^2 := ((horizon_compare h).1.trans hT').trans (by nlinarith only [hp])
  linarith only [hu,mul_le_mul_of_nonneg_left hJ (show 0 ≤ (sampleCount A:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hb hd.le,hl]

end KacChapterSeven
