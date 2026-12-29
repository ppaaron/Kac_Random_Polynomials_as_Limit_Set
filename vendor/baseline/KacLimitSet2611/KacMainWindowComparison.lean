import KacLimitSet2611.KacAbelDerivative
import KacLimitSet2611.KacMainWindowScales
import KacLimitSet2611.IntervalZeroStability

/-! A logarithmic prefix comparison gives exponentially small value
and derivative errors throughout each signed, reversed main window. -/
open Filter Set
open scoped BigOperators

namespace KacLimitSet2611

theorem differentiable_kacSechEval (ξ : ℕ → ℝ) (n : ℕ) :
    Differentiable ℝ (kacSechEval ξ n) := by
  intro t
  have h := (hasDerivAt_sech_reciprocal t).mul
    ((hasDerivAt_kacEval ξ n (Real.tanh t)).comp t (hasDerivAt_tanh_reciprocal t))
  exact h.differentiableAt

private theorem kacSechEval_fun_sub (ξ g : ℕ → ℝ) (n : ℕ) :
    (fun t => kacSechEval ξ n t - kacSechEval g n t) = kacSechEval (fun j => ξ j - g j) n := by
  funext t
  simp only [kacSechEval, kacEval, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem LogarithmicKacPrefixApproximation.eventually_reverseSechEval_close
    {ξ g : ℕ → ℝ} (h : LogarithmicKacPrefixApproximation ξ g)
    {β κ : ℝ} (hβ : 0 < β) (hκβ : κ < β) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, |σ|=1 → ∀ t ≥ kacMainWindowStart β n,
      let f := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n
      let fG := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n g)) n
      let δ := Real.exp (-kacMainWindowStart κ n)
      |f t - fG t| < δ ∧ |deriv f t - deriv fG t| < δ := by
  obtain ⟨C,hC,h⟩ := h
  filter_upwards [
    eventually_log_mul_exp_neg_lt_mainWindow_error hβ hκβ (C := 28*C) (mul_nonneg (by norm_num) hC)]
    with n hn σ hσ t ht
  dsimp only
  let X := signedKacCoefficients σ (reverseKacCoefficients n ξ)
  let Y := signedKacCoefficients σ (reverseKacCoefficients n g)
  let H := 2*C*Real.log ((n:ℝ)+3)
  have hlog : 0 ≤ Real.log ((n:ℝ)+3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num) hC) hlog
  have h₀ : 0 ≤ t := (Real.rpow_nonneg (Real.log_natCast_nonneg n) _).trans ht
  have hprefix (k : ℕ) (hk : k ≤ n+1) :
      |∑ j ∈ Finset.range k, (X j-Y j)| ≤ H := by
    simpa only [X,Y,H,signedKacCoefficients,kacSignedPrefixDifference,mul_sub] using
      abs_kacSignedPrefixDifference_reverse_le hC h hσ hk
  obtain ⟨hv,hd⟩ := kacSechEval_value_and_deriv_le_of_abs_prefix h₀ hH hprefix
  have hv' := calc
    |kacSechEval (fun j => X j-Y j) n t| ≤ 2*H*Real.exp (-t) := hv
    _ ≤ 14*H*Real.exp (-t) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith only [hH]
    _ = 28*C*Real.log ((n:ℝ)+3)*Real.exp (-t) := by unfold H; ring
    _ < Real.exp (-kacMainWindowStart κ n) := hn t ht
  have hd' := hd.trans_lt ((by unfold H; ring :
    14*H*Real.exp (-t)=28*C*Real.log ((n:ℝ)+3)*Real.exp (-t)).trans_lt (hn t ht))
  have he := kacSechEval_fun_sub X Y n
  change |kacSechEval X n t-kacSechEval Y n t| < _ ∧
    |deriv (kacSechEval X n) t-deriv (kacSechEval Y n) t| < _
  refine ⟨?_,?_⟩
  · simpa only [← congrFun he t] using hv'
  · rw [←(deriv_fun_sub (differentiable_kacSechEval X n t) (differentiable_kacSechEval Y n t)), he]
    exact hd'

theorem LogarithmicKacPrefixApproximation.eventually_reverseSechEval_count_eq_on_good_interval
    {ξ g : ℕ → ℝ} (h : LogarithmicKacPrefixApproximation ξ g)
    {β κ : ℝ} (hβ : 0 < β) (hκβ : κ < β) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, |σ|=1 → ∀ a b : ℝ, kacMainWindowStart β n ≤ a →
      let f := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n ξ)) n
      let fG := kacSechEval (signedKacCoefficients σ (reverseKacCoefficients n g)) n
      let δ := Real.exp (-kacMainWindowStart κ n)
      δ < |fG a| → δ < |fG b| →
      (∀ t ∈ Icc a b, |fG t| ≤ δ → δ ≤ |deriv fG t|) →
      {t | t ∈ Icc a b ∧ f t=0}.ncard = {t | t ∈ Icc a b ∧ fG t=0}.ncard := by
  filter_upwards [h.eventually_reverseSechEval_close hβ hκβ] with n hn σ hσ a b ha
  dsimp only
  intro hl hr ht
  symm
  refine interval_ncard_eq_of_small_value_derivative_perturbation (Real.exp_pos _)
    (differentiable_kacSechEval _ _).continuous (differentiable_kacSechEval _ _).continuous hl hr
    (fun t ht => ?_) (fun t ht => ?_) ht
  · rw [abs_sub_comm]
    exact (hn σ hσ t (ha.trans ht.1)).1
  · rw [abs_sub_comm]
    exact (hn σ hσ t (ha.trans ht.1)).2

end KacLimitSet2611

