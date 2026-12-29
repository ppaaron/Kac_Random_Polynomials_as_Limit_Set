import KacLimitSet2611.KacMainWindowC1Comparison
import KacLimitSet2611.GaussianDegreeShift
import KacLimitSet2611.KacIidSquareRootPrefix
import KacLimitSet2611.KacSquareRootPrefixC1
import KacLimitSet2611.StandardizedConvolutionCDFRate
import KacLimitSet2611.GaussianPairIntensityDecay

/-! The bilateral Gaussian processes of consecutive degrees satisfy
an exact one-step recurrence. On the growing main window, its extra
coefficient and its multiplier contribute an exponentially small C¹ error. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_gaussianSignedDegreeRow_succ_sub_eq {σ : ℝ} (hσ : |σ|=1) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ (n : ℕ) (t : ℝ),
      σ*gaussianRegularProcess t (gaussianSignedDegreeRow σ (n+1) ω) -
        gaussianRegularProcess t (gaussianSignedDegreeRow σ n ω) =
      (σ*ω ((n:ℤ)+1))*(Real.cosh t)⁻¹ +
        (Real.tanh t-1)*gaussianRegularProcess t (gaussianSignedDegreeRow σ n ω) := by
  filter_upwards [ae_gaussianSignedDegreeRow_regularProcess hσ,gaussianDegree_shift_expansion_ae]
    with ω hp hshift
  intro n t
  have hcosh : Real.cosh (σ*t)=Real.cosh t := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤ 1)).mp hσ with rfl | rfl <;> simp
  have htanh : Real.tanh (σ*t)=σ*Real.tanh t := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤ 1)).mp hσ with rfl | rfl <;> simp
  have hsq : σ*σ=1 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤ 1)).mp hσ with rfl | rfl <;> norm_num
  have h := hshift (n:ℤ) 1 (σ*t)
  simp only [Nat.cast_one,pow_one,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,sub_zero,
    pow_zero,mul_one,hcosh,htanh] at h
  rw [hp (n+1) t,hp n t,Nat.cast_add,Nat.cast_one,h]
  linear_combination (Real.tanh t*gaussianDegreeProcess (n:ℤ) (σ*t) ω)*hsq

private theorem c1_succ_error_le {f q : ℝ → ℝ} (hf : Differentiable ℝ f) (hq : Differentiable ℝ q)
    {c B t : ℝ} (ht : 0≤ t) (hc : |c|≤ B) (hF : |f t|≤ B) (hD : |deriv f t|≤ B)
    (he : (fun u => q u-f u) =
      fun u => c*(Real.cosh u)⁻¹ + (Real.tanh u-1)*f u) :
    |f t-q t|≤ 6*B*Real.exp (-t) ∧ |deriv f t-deriv q t|≤ 6*B*Real.exp (-t) := by
  let s := (Real.cosh t)⁻¹
  have hs : 0 ≤ s := (inv_pos.mpr (Real.cosh_pos t)).le
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  have hb : 0≤ B := (abs_nonneg c).trans hc
  have hw : 0≤ Real.tanh t := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono.monotone ht
  have hsE : s≤ 2*Real.exp (-t) := by simpa only [abs_of_nonneg ht] using inv_cosh_le_exp_abs t
  have htanh : |Real.tanh t-1|≤ s := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.tanh_lt_one t).le),neg_sub,
      ←abs_of_nonneg hw]
    exact one_sub_abs_tanh_le_sech t
  have hsder : |(-Real.tanh t)*s|≤ s := by
    rw [abs_mul,abs_neg,abs_of_nonneg hs]
    exact mul_le_of_le_one_left hs (Real.abs_tanh_lt_one _).le
  have htder : |s^2|≤ s := by
    rw [abs_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_of_le_one_left hs hs₁
  have hDeriv : deriv q t-deriv f t =
      c*(-Real.tanh t*s)+(s^2*f t+(Real.tanh t-1)*deriv f t) := by
    have h₁ := ((hq t).hasDerivAt.sub (hf t).hasDerivAt)
    change HasDerivAt (fun u => q u-f u) _ t at h₁
    rw [he] at h₁
    have h₂ := ((hasDerivAt_sech_reciprocal t).const_mul c).add
      (((hasDerivAt_tanh_reciprocal t).sub_const 1).mul (hf t).hasDerivAt)
    exact h₁.unique h₂
  have hm : s*B ≤ (2*Real.exp (-t))*B := mul_le_mul_of_nonneg_right hsE hb
  constructor
  · rw [abs_sub_comm,congrFun he t]
    have h₁ : |c*s|≤ B*s := by
      rw [abs_mul,abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right hc hs
    have h₂ : |(Real.tanh t-1)*f t|≤ s*B := by
      rw [abs_mul]
      exact mul_le_mul htanh hF (abs_nonneg _) hs
    exact (abs_add_le _ _).trans (by nlinarith only [h₁,h₂,hm,mul_nonneg hb (Real.exp_pos (-t)).le])
  · rw [abs_sub_comm,hDeriv]
    have h₁ : |c*(-Real.tanh t*s)|≤ B*s := by
      rw [abs_mul]
      exact mul_le_mul hc hsder (abs_nonneg _) hb
    have h₂ : |s^2*f t|≤ s*B := by
      rw [abs_mul]
      exact mul_le_mul htder hF (abs_nonneg _) hs
    have h₃ : |(Real.tanh t-1)*deriv f t|≤ s*B := by
      rw [abs_mul]
      exact mul_le_mul htanh hD (abs_nonneg _) hs
    exact (abs_add_le _ _).trans (by
      have h := abs_add_le (s^2*f t) ((Real.tanh t-1)*deriv f t)
      nlinarith only [h₁,h₂,h₃,h,hm])

theorem ae_gaussianSignedDegreeRow_succ_C1_close {σ β κ : ℝ}
    (hσ : |σ|=1) (hβ : 0<β) (hκβ : κ<β) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n),
        let f := fun u => gaussianRegularProcess u (gaussianSignedDegreeRow σ n ω)
        let q := fun u => σ*gaussianRegularProcess u (gaussianSignedDegreeRow σ (n+1) ω)
        |f t-q t|<kacMainTolerance κ n ∧ |deriv f t-deriv q t|<kacMainTolerance κ n := by
  obtain ⟨A,hA,hpre⟩ := exists_ae_signed_reverse_squareRoot_prefix
    hasAbsoluteExponentialMoment_standardGaussian
    (show (∫ x : ℝ,x ∂gaussianReal 0 1)=0 from integral_id_gaussianReal)
  have hpre' := gaussianForwardCoefficients_preserving.quasiMeasurePreserving.ae hpre
  have hNext := hpre'.mono (fun _ h => (tendsto_add_atTop_nat 1).eventually h)
  filter_upwards [hpre',hNext,ae_gaussianDegreeProcess_signed_C1_truncation_le 0 0,
    ae_gaussianSignedDegreeRow_succ_sub_eq hσ,ae_gaussianSignedDegreeRow_regularProcess hσ]
    with ω hp hNext htr hshift hpath
  let D := 280*A+2
  have hD : 0≤ D := by unfold D; positivity
  filter_upwards [hp,hNext,htr,eventually_log_mul_exp_neg_lt_mainWindow_error hβ hκβ
    (show 0≤ 6*D by positivity),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℕ)] with n hpreN hsucc htrN he hL hn t ht
  let L := Real.log ((n:ℝ)+3)
  have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hL₁ : 1≤ L := hL.trans (Real.log_le_log hn₀ (by linarith))
  have hL₂ : Real.log ((n:ℝ)+1)≤ L := Real.log_le_log (by positivity) (by linarith)
  have hL₃ : Real.log (((n+1:ℕ):ℝ)+1)≤ L :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have ht₀ : 0≤ t := (Real.rpow_nonneg (Real.log_natCast_nonneg n) β).trans ht.1
  let f (u : ℝ) := gaussianRegularProcess u (gaussianSignedDegreeRow σ n ω)
  let q (u : ℝ) := σ*gaussianRegularProcess u (gaussianSignedDegreeRow σ (n+1) ω)
  have hf : Differentiable ℝ f := fun u =>
    (gaussianRegularProcess_analytic _ u (mem_univ u)).differentiableAt
  have hq : Differentiable ℝ q := (differentiable_const (c:=σ)).mul
    (fun u => (gaussianRegularProcess_analytic _ u (mem_univ u)).differentiableAt)
  have hfeq : f = fun u => gaussianDegreeProcess (n:ℤ) (σ*u) ω := funext (hpath n)
  have htr' := htrN σ hσ t (by simpa only [abs_of_nonneg ht₀,add_zero] using ht.2)
  dsimp only at htr'
  rw [←congrFun hfeq t,←hfeq,pow_zero,inv_one] at htr'
  have hv := kacSechEval_value_and_deriv_le_of_sqrt_prefix ht₀
    (mul_nonneg hA.le (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n))))
    (fun k hk => hpreN k hk σ hσ)
  have hcoef : |σ*ω ((n:ℤ)+1)|≤ D*L := by
    have hc := hsucc 1 (by omega) 1 (by norm_num)
    simp only [Finset.range_one,Finset.sum_singleton,signedKacCoefficients,one_pow,one_mul,
      reverseKacCoefficients,Nat.sub_zero,gaussianForwardCoefficients,Nat.cast_add,Nat.cast_one,
      Nat.cast_one] at hc
    rw [abs_mul,hσ,one_mul]
    have h₂ : Real.sqrt ((1:ℝ)+1)≤ 2 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤ 2)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    push_cast at hL₃
    have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hL₃ hA.le) h₂
      (Real.sqrt_nonneg _) (mul_nonneg hA.le (zero_le_one.trans hL₁))
    apply hc.trans (h₃.trans ?_)
    change A*L*2 ≤ D*L
    dsimp only [D]
    nlinarith only [mul_nonneg hA.le (zero_le_one.trans hL₁),hL₁]
  let P := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n (gaussianForwardCoefficients ω))) n
  have hAbs (x y : ℝ) : |x|≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  have hV : |f t|≤ D*L := by
    refine (hAbs (f t) (P t)).trans ?_
    have h := mul_le_mul_of_nonneg_left hL₂ hA.le
    dsimp only [D,P]
    nlinarith only [htr'.1,hv.1,h,hL₁,mul_nonneg hA.le (zero_le_one.trans hL₁)]
  have hDer : |deriv f t|≤ D*L := by
    refine (hAbs (deriv f t) (deriv P t)).trans ?_
    have h := mul_le_mul_of_nonneg_left hL₂ hA.le
    dsimp only [D,P]
    nlinarith only [htr'.2,hv.2,h,hL₁]
  have hb := c1_succ_error_le hf hq ht₀ hcoef hV hDer (funext (hshift n))
  have he' : 6*(D*L)*Real.exp (-t)<kacMainTolerance κ n := by
    rw [←mul_assoc]
    exact (he t ht.1).trans (by
      unfold kacMainTolerance
      nlinarith only [Real.exp_pos (-kacMainWindowStart κ n)])
  exact ⟨hb.1.trans_lt he',hb.2.trans_lt he'⟩

end KacLimitSet2611
