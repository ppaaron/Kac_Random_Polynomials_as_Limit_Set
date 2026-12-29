import KacLimitSet2611.KacLogJetScaleBounds

/-! A deterministic large-index cutoff under a bound on coefficient
magnitudes, using an upper tail of the logarithmic derivative weight. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem sum_logDerivativeWeight_tail_le {t R : ℝ} (ht : 0 < t) (ht₁ : t≤1)
    {q : ℕ} (hR : 4*(q:ℝ)≤R) (D : Finset ℕ)
    (hD : ∀ i∈D,R≤t*(i:ℝ)) :
    ∑ i∈D,t^q*kacLogDerivativeWeight t q i ≤
      kacLogDerivativePeak q*(12/t)*Real.exp (-R/8) := by
  have hterm (i : ℕ) (hi : i∈D) : t^q*kacLogDerivativeWeight t q i ≤
      kacLogDerivativePeak q*Real.exp (-R/8)*Real.exp (-((t/4)*(i:ℝ))/2) := by
    rw [pow_mul_logDerivativeWeight]
    refine (logDerivativeWeight_scaled_le_peak_mul_exp (hR.trans (hD i hi))).trans ?_
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (kacLogDerivativePeak_pos _).le
    apply Real.exp_le_exp.mpr
    linarith only [hD i hi]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [←Finset.mul_sum]
  have he := geometricDerivativeKernel_sum_le (t:=t/4) (by positivity)
    (by linarith only [ht₁]) D
  have h : 3/(t/4)=12/t := by field_simp [ht.ne']; norm_num
  rw [h] at he
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg (kacLogDerivativePeak_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)

theorem abs_normalizedLogDerivative_suffix_le
    {t R C : ℝ} (ht : 0 < t) (ht₁ : t≤1/2) {q : ℕ} (hR : 4*(q:ℝ)≤R)
    (F D : Finset ℕ) (hF : kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1 ⊆ F)
    (hD : ∀ i∈D,R≤t*(i:ℝ)) (ξ : ℕ → ℝ) (hC : 0≤C) (hξ : ∀ i∈D,|ξ i|≤C) :
    |∑ i∈D,(kacLogDerivativeWeight t q i/kacLogDerivativeScale F t q)*ξ i| ≤
      (12*Real.sqrt 2*Real.exp 1)*(C/Real.sqrt t)*Real.exp (-R/8) := by
  let P := kacLogDerivativePeak q
  let S := t^q*kacLogDerivativeScale F t q
  let U := Real.sqrt (2*t)
  let L := P*Real.exp (-1)/U
  have hP : 0<P := kacLogDerivativePeak_pos _
  have hU : 0<U := by unfold U; positivity
  have hL : 0<L := div_pos (mul_pos hP (Real.exp_pos _)) hU
  have hS : L≤S := peak_div_sqrt_le_pow_mul_kacLogDerivativeScale ht ht₁ q F hF
  have hS₀ : 0<S := hL.trans_le hS
  have ht' := Real.sqrt_pos.mpr ht
  have hU' : U=Real.sqrt 2*Real.sqrt t := Real.sqrt_mul (by norm_num : 0≤(2:ℝ)) _
  have he (i : ℕ) : kacLogDerivativeWeight t q i/kacLogDerivativeScale F t q =
      (t^q*kacLogDerivativeWeight t q i)/S := by
    unfold S
    exact (mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')).symm
  have hW (i : ℕ) : 0≤(t^q*kacLogDerivativeWeight t q i)/S := by
    unfold kacLogDerivativeWeight
    positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [he,abs_mul,abs_of_nonneg (hW _)]
  calc
    _ ≤ ∑ i∈D,(t^q*kacLogDerivativeWeight t q i)/S*C := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hξ i hi) (hW i)
    _ = ((∑ i∈D,t^q*kacLogDerivativeWeight t q i)/S)*C := by
      rw [←Finset.sum_mul,←Finset.sum_div]
    _ ≤ ((P*(12/t)*Real.exp (-R/8))/L)*C := by
      apply mul_le_mul_of_nonneg_right _ hC
      refine (div_le_div_of_nonneg_right (sum_logDerivativeWeight_tail_le ht
        (ht₁.trans (by norm_num)) hR D hD) hS₀.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hL hS
    _ = _ := by
      unfold L
      rw [hU',Real.exp_neg,←Real.sq_sqrt ht.le]
      field_simp [hP.ne',ht'.ne',(Real.exp_pos 1).ne',(Real.sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne']
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]

end KacLimitSet2611

