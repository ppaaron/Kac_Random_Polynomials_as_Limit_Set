import KacLimitSet2611.KacFixedPowerPrefixBound
import KacLimitSet2611.KacForwardRateStripComparison

/-! The power saving implies the exponentially accurate forward
comparison needed by the fixed Gaussian strip. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

private theorem eventually_degree_inverse_lt_forwardTolerance :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ gaussianFiniteCoreEndpoint n+1 →
      ((n:ℝ)+1)⁻¹ < gaussianForwardTolerance j/2 := by
  filter_upwards [eventually_gaussianFiniteCoreLength_bounds,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (4:ℝ)),
    eventually_ge_atTop (1:ℕ)] with n hB hL hn j hj
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (show 0 < n from hn))
    (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  have htwo := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h : -Real.log ((n:ℝ)+1) < -(j:ℝ)/4-Real.log 2 := by
    linarith only [hB.2,hL,hj,hlog,htwo]
  calc
    _ = Real.exp (-Real.log ((n:ℝ)+1)) := by rw [Real.exp_neg,Real.exp_log hN]
    _ < Real.exp (-(j:ℝ)/4-Real.log 2) := Real.exp_lt_exp.mpr h
    _ = _ := by unfold gaussianForwardTolerance; rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num)]; ring

private theorem eventually_power_forward_coupling_error_le {C : ℝ} :
    ∀ᶠ j : ℕ in atTop, 294*C*Real.exp (-(1/65536:ℝ)*(j:ℝ)) ≤
      gaussianForwardRateTolerance (1/131072) j/2 := by
  let q : ℝ := 1/131072
  have hq : 0<q := by norm_num [q]
  have ht : Tendsto (fun j : ℕ => q*(j:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hq
  have hzero : Tendsto (fun j : ℕ => 294*C*Real.exp (-(q*(j:ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (294*C))
  have h := hzero.eventually (eventually_le_nhds (show 0 < (1/2:ℝ) by norm_num))
  filter_upwards [h] with j hj
  change 294*C*Real.exp (-(q*(j:ℝ)))≤1/2 at hj
  have hh := mul_le_mul_of_nonneg_right hj (Real.exp_pos (-(q*(j:ℝ)))).le
  rw [mul_assoc,←Real.exp_add] at hh
  change _ ≤ (Real.exp (-q*(j:ℝ)))/2
  rw [show -(1/65536:ℝ)*(j:ℝ) = -(q*(j:ℝ)) + -(q*(j:ℝ)) by unfold q; ring]
  refine hh.trans_eq ?_
  simp only [neg_mul]
  ring

theorem ae_kacForwardUnitC1Approximation_of_power_prefix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ G : Ω → ℕ → ℝ) (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ∀ σ : ℝ, |σ|=1 →
      |kacSignedPrefixDifference (ξ ω) (G ω) σ k|≤2*(k:ℝ)^(1/2-1/65536:ℝ))
    {σ : ℝ} (hσ : |σ|=1) :
    ∀ᵐ ω ∂μ, KacForwardUnitC1Approximation (1/131072) σ (ξ ω) (G ω) := by
  have hS := signedKacCoefficients_measurePreserving hσ
  have hgauss := (hS.comp hG).quasiMeasurePreserving.ae (ae_gaussian_forward_C1_truncation_le 1 1)
  filter_upwards [hc,hgauss] with ω hω hgaussω
  obtain ⟨C,hC,hpre⟩ := exists_signed_prefix_power_bound_of_eventually (by norm_num) hω
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_power_forward_coupling_error_le (C:=C))
  refine ⟨J,?_⟩
  filter_upwards [hgaussω,eventually_degree_inverse_lt_forwardTolerance] with n htG hdegree j hj t ht htb
  dsimp only
  let X := signedKacCoefficients σ (ξ ω)
  let Y := signedKacCoefficients σ (G ω)
  let f := kacSechEval X n
  let h := kacSechEval Y n
  let F := fun u => gaussianRegularProcess u Y
  let δ := gaussianForwardRateTolerance (1/131072) j
  have ht₀ : 0 ≤ t := (Nat.cast_nonneg j).trans ht.1
  have hpre' (k : ℕ) (_ : k ≤ n+1) :
      |∑ i ∈ Finset.range k,(X i-Y i)| ≤ C*((k:ℝ)+1)^(1/2-1/65536:ℝ) := by
    simpa only [kacSignedPrefixDifference,X,Y,signedKacCoefficients,mul_sub] using hpre k σ hσ
  have hval := kacSechEval_sub_C1_le_of_power_prefix hC.le (η:=1/65536) (by norm_num)
    (by norm_num) ht₀ hpre'
  have hscale : 294*C*Real.exp (-(1/65536:ℝ)*t) ≤ δ/2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.1 (by norm_num)))
      (by positivity)).trans (hJ j hj)
  have hOld : gaussianForwardTolerance j ≤ δ := by
    unfold δ gaussianForwardTolerance gaussianForwardRateTolerance
    apply Real.exp_le_exp.mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have hga := htG t (by rw [abs_of_nonneg ht₀]; exact htb)
  have hd := (hdegree j (ht.1.trans htb)).trans_le (div_le_div_of_nonneg_right hOld (by norm_num))
  dsimp only at hga
  rw [pow_one] at hga
  have hga₀ : |h t-F t| < δ/2 := by
    simpa only [h,F,Y,Function.comp_apply,abs_sub_comm] using hga.1.trans_lt hd
  have hga₁ : |deriv h t-deriv F t| < δ/2 := by
    simpa only [h,F,Y,Function.comp_apply,abs_sub_comm] using hga.2.trans_lt hd
  change |f t-F t| < δ ∧ |deriv f t-deriv F t| < δ
  exact ⟨(abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (hval.1.trans hscale) hga₀).trans_eq (by ring)),
    (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (hval.2.trans hscale) hga₁).trans_eq (by ring))⟩

end KacLimitSet2611
