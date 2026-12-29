import KacLimitSet2611.KacForwardAbelC1
import KacLimitSet2611.GaussianForwardUnitGood
import KacLimitSet2611.GaussianForwardSignedLaw

/-! The comparison holds uniformly in forward degree on late unit cells
inside the Gaussian finite core and its fixed extension. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem ae_gaussian_forward_C1_truncation_le (M : ℕ) (c : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ gaussianFiniteCoreEndpoint n+c →
        let f := fun u => gaussianRegularProcess u ω
        let d := (((n:ℝ)+1)^M)⁻¹
        |f t-kacSechEval ω n t| ≤ d ∧ |deriv f t-deriv (kacSechEval ω n) t| ≤ d := by
  filter_upwards [ae_eventually_notMem_of_summable_measureReal summable_gaussianFiniteCoefficientEnvelopeBad,
    gaussianRegularProcess_powerSeries_ae] with ω hω hseries
  have he : (fun t => gaussianRegularProcess t ω)=kacSechPowerSeries ω := funext hseries
  filter_upwards [hω,eventually_kacSechCore_value_deriv_truncation_le M c] with n hnb htr t ht
  have henv (j : ℕ) : |ω j| ≤ ((n:ℝ)+1)*((j:ℝ)+1) := not_lt.mp (fun h => hnb ⟨j,h⟩)
  dsimp only
  rw [congrFun he t,he]
  exact htr ω henv t ht

private theorem eventually_forward_coupling_error_le {C : ℝ} :
    ∀ᶠ j : ℕ in atTop, 156*C*((j:ℝ)+2)*Real.exp (-(j:ℝ)) ≤ gaussianForwardTolerance j/2 := by
  have hscale : Tendsto (fun j : ℕ => (3/4:ℝ)*(j:ℝ)) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop
  have h₁ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale).const_mul (4/3:ℝ)
  have h₂ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).const_mul (2:ℝ)
  have h := (h₁.add h₂).const_mul (156*C)
  simp only [mul_zero,zero_add] at h
  have ht : Tendsto (fun j : ℕ => 156*C*((j:ℝ)+2)*Real.exp (-(3/4*(j:ℝ)))) atTop (𝓝 0) := by
    refine h.congr (fun j => ?_)
    dsimp only [Function.comp_apply]
    rw [pow_one]
    ring
  filter_upwards [ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2))] with j hj
  have hd : 0 < gaussianForwardTolerance j := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_right hj hd.le
  change 156*C*((j:ℝ)+2)*Real.exp (-(3/4*(j:ℝ)))*gaussianForwardTolerance j ≤
    1/2*gaussianForwardTolerance j at hm
  unfold gaussianForwardTolerance at hm ⊢
  rw [mul_assoc (156*C*((j:ℝ)+2)),←Real.exp_add,show -(3/4*(j:ℝ))+ -(j:ℝ)/4= -(j:ℝ) by ring] at hm
  linarith only [hm]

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

theorem ae_kacForward_signed_C1_close_to_gaussian_of_logarithmic_coupling
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ G : Ω → ℕ → ℝ) (hG : MeasurePreserving G μ gaussianCoefficientMeasure)
    (hc : ∀ᵐ ω ∂μ, LogarithmicKacPrefixApproximation (ξ ω) (G ω))
    {σ : ℝ} (hσ : |σ|=1) :
    ∀ᵐ ω ∂μ, ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j ≥ J,
      ∀ t∈Icc (j:ℝ) ((j:ℝ)+1), t ≤ gaussianFiniteCoreEndpoint n+1 →
        let f := kacSechEval (signedKacCoefficients σ (ξ ω)) n
        let F := fun u => gaussianRegularProcess u (signedKacCoefficients σ (G ω))
        |f t-F t| < gaussianForwardTolerance j ∧
          |deriv f t-deriv F t| < gaussianForwardTolerance j := by
  have hS := signedKacCoefficients_measurePreserving hσ
  have hgauss := (hS.comp hG).quasiMeasurePreserving.ae (ae_gaussian_forward_C1_truncation_le 1 1)
  filter_upwards [hc,hgauss] with ω ⟨C,hC,hpre⟩ hgaussω
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_forward_coupling_error_le (C:=C))
  refine ⟨J,?_⟩
  filter_upwards [hgaussω,eventually_degree_inverse_lt_forwardTolerance] with n htG hdegree j hj t ht htb
  dsimp only
  let X := signedKacCoefficients σ (ξ ω)
  let Y := signedKacCoefficients σ (G ω)
  let f := kacSechEval X n
  let h := kacSechEval Y n
  let δ := gaussianForwardTolerance j
  have ht₀ : 0 ≤ t := (Nat.cast_nonneg j).trans ht.1
  have hpre' (k : ℕ) (_ : k ≤ n+1) :
      |∑ i ∈ Finset.range k,(X i-Y i)| ≤ (2*C)*Real.log ((k:ℝ)+1) := by
    by_cases hk : k=0
    · simp [hk]
    · have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hl : Real.log ((k:ℝ)+2) ≤ 2*Real.log ((k:ℝ)+1) := calc
        _ ≤ Real.log (((k:ℝ)+1)^2) := Real.log_le_log (by positivity) (by nlinarith only [hk₁,sq_nonneg (k:ℝ)])
        _ = _ := by rw [Real.log_pow]; norm_num
      have h := (hpre k σ hσ).trans (mul_le_mul_of_nonneg_left hl hC)
      simpa only [kacSignedPrefixDifference,X,Y,signedKacCoefficients,mul_sub,mul_left_comm C 2,mul_assoc] using h
  have hval := kacSechEval_value_and_deriv_le_of_log_prefix ht₀ (show 0 ≤ 2*C by positivity) hpre'
  have he : kacSechEval (fun i => X i-Y i) n=f-h := by
    funext u
    simp only [Pi.sub_apply,f,h,kacSechEval,kacEval,sub_mul,Finset.sum_sub_distrib,mul_sub]
  rw [he,deriv_sub (differentiable_kacSechEval X n t) (differentiable_kacSechEval Y n t)] at hval
  have hscale : 78*(2*C)*(1+t)*Real.exp (-t) ≤ δ/2 := by
    calc
      _ ≤ 156*C*((j:ℝ)+2)*Real.exp (-(j:ℝ)) := by
        have hleft : 78*(2*C)*(1+t) ≤ 156*C*((j:ℝ)+2) := by
          have hmul := mul_le_mul_of_nonneg_left (show 1+t ≤ (j:ℝ)+2 by linarith only [ht.2])
            (show 0 ≤ 156*C by positivity)
          linarith only [hmul]
        exact mul_le_mul hleft (Real.exp_le_exp.mpr (neg_le_neg ht.1)) (Real.exp_pos _).le
          (by positivity)
      _ ≤ _ := hJ j hj
  have hga := htG t (by rw [abs_of_nonneg ht₀]; exact htb)
  have hd := hdegree j (ht.1.trans htb)
  dsimp only at hga
  rw [pow_one] at hga
  let F := fun u => gaussianRegularProcess u Y
  have hga₀ : |h t-F t| < δ/2 := by
    simpa only [h,F,Y,Function.comp_apply,abs_sub_comm] using hga.1.trans_lt hd
  have hga₁ : |deriv h t-deriv F t| < δ/2 := by
    simpa only [h,F,Y,Function.comp_apply,abs_sub_comm] using hga.2.trans_lt hd
  change |f t-F t| < δ ∧ |deriv f t-deriv F t| < δ
  constructor
  · calc
      _ ≤ |f t-h t|+|h t-F t| := abs_sub_le _ _ _
      _ < δ/2+δ/2 := add_lt_add_of_le_of_lt (hval.1.trans hscale) hga₀
      _ = _ := by ring
  · calc
      _ ≤ |deriv f t-deriv h t|+|deriv h t-deriv F t| := abs_sub_le _ _ _
      _ < δ/2+δ/2 := add_lt_add_of_le_of_lt (hval.2.trans hscale) hga₁
      _ = _ := by ring

end KacLimitSet2611
