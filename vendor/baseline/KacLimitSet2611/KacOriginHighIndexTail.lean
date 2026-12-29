import KacLimitSet2611.KacLogJetScaleBounds

/-! A coefficient block at large index has exponentially small normalized
variance weight. A fixed-width neighborhood of the peak supplies the scale. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem sum_sq_logDerivativeWeight_tail_le {t R : ℝ} (ht : 0 < t) (ht₁ : t≤1)
    {q : ℕ} (hR : 4*(q:ℝ)≤R) (D : Finset ℕ)
    (hD : ∀ i∈D,R≤t*(i:ℝ)) :
    ∑ i∈D,(t^q*kacLogDerivativeWeight t q i)^2 ≤
      (kacLogDerivativePeak q)^2*(6/t)*Real.exp (-R/4) := by
  have hterm (i : ℕ) (hi : i∈D) : (t^q*kacLogDerivativeWeight t q i)^2 ≤
      (kacLogDerivativePeak q)^2*Real.exp (-R/4)*Real.exp (-((t/2)*(i:ℝ))/2) := by
    rw [pow_mul_logDerivativeWeight]
    have hh := logDerivativeWeight_scaled_le_peak_mul_exp (hR.trans (hD i hi))
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
    rw [mul_pow,pow_two (Real.exp _),←Real.exp_add,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    linarith only [hD i hi]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [←Finset.mul_sum]
  have he := geometricDerivativeKernel_sum_le (t:=t/2) (by positivity)
    (by linarith only [ht₁]) D
  have h : 3/(t/2)=6/t := by field_simp [ht.ne']; norm_num
  rw [h] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem sum_sq_normalizedLogDerivativeWeight_tail_le {t R : ℝ}
    (ht : 0 < t) (ht₁ : t≤1/2) {q : ℕ} (hR : 4*(q:ℝ)≤R)
    (F D : Finset ℕ) (hF : kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1 ⊆ F)
    (hD : ∀ i∈D,R≤t*(i:ℝ)) :
    ∑ i∈D,(kacLogDerivativeWeight t q i/kacLogDerivativeScale F t q)^2 ≤
      (12*Real.exp 2)*Real.exp (-R/4) := by
  let P := kacLogDerivativePeak q
  let S := t^q*kacLogDerivativeScale F t q
  have hP : 0<P := kacLogDerivativePeak_pos _
  have ht' : 0<2*t := by positivity
  have hS := peak_div_sqrt_le_pow_mul_kacLogDerivativeScale ht ht₁ q F hF
  change P*Real.exp (-1)/Real.sqrt (2*t)≤S at hS
  have hL : 0<P*Real.exp (-1)/Real.sqrt (2*t) :=
    div_pos (mul_pos hP (Real.exp_pos _)) (Real.sqrt_pos.mpr ht')
  have hS₀ : 0<S := hL.trans_le hS
  have hS₂ := pow_le_pow_left₀ hL.le hS 2
  rw [div_pow,Real.sq_sqrt ht'.le,mul_pow,pow_two (Real.exp _),←Real.exp_add] at hS₂
  have he (i : ℕ) : kacLogDerivativeWeight t q i/kacLogDerivativeScale F t q =
      (t^q*kacLogDerivativeWeight t q i)/S := by
    unfold S
    exact (mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')).symm
  simp_rw [he,div_pow]
  rw [←Finset.sum_div]
  refine (div_le_div_of_nonneg_right (sum_sq_logDerivativeWeight_tail_le ht
    (ht₁.trans (by norm_num)) hR D hD) (sq_nonneg S)).trans ?_
  change P^2*(6/t)*Real.exp (-R/4)/S^2 ≤ _
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hS₂).trans_eq ?_
  have hEx : Real.exp ((-1:ℝ)+ -1) = (Real.exp 2)⁻¹ := by
    rw [show ((-1:ℝ)+ -1)= -2 by norm_num,Real.exp_neg]
  rw [hEx]
  field_simp [hP.ne',ht.ne',(Real.exp_pos 2).ne']
  ring

end KacLimitSet2611

