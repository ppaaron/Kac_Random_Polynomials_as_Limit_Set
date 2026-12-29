import KacLimitSet2611.KacDerivativePeakEntropy
import KacLimitSet2611.KacLogDerivativeEnvelope
import KacLimitSet2611.KacOriginDimensionExponent
import Mathlib

/-! On a sufficiently short logarithmic interval the factorial gain from
many roots dominates the cost of normalizing the low derivatives. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem kacLogDerivativePeak_le_factorial {v : ℕ} (hv : 0 < v) :
    kacLogDerivativePeak v≤(v.factorial:ℝ) := by
  have he : kacLogDerivativePeak v=((v:ℝ)/Real.exp 1)^v := by
    unfold kacLogDerivativePeak
    rw [div_pow,←Real.exp_nat_mul,mul_one,Real.exp_neg,div_eq_mul_inv]
  exact he.trans_le (div_exp_pow_le_nat_factorial hv)

theorem kacOrigin_factorial_gain {t : ℝ} (ht : 0 < t) (ht₁ : t≤1/2)
    {q h : ℕ} (hq : 0 < q) (hq' : 2*q≤h) (F : Finset ℕ)
    (hF : kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1 ⊆ F) :
    kacLogDerivativeEnvelope t h*(t/64)^(h-q)/((h-q).factorial:ℝ)/
      kacLogDerivativeScale F t q ≤
        (4*Real.exp 1*Real.sqrt (h:ℝ))*((1/4:ℝ)^h) := by
  let v := h-q
  let P := kacLogDerivativePeak q
  let Q := kacLogDerivativePeak h
  let S := kacLogDerivativeScale F t q
  let N := Real.sqrt (8*(h:ℝ)/t)
  let T := Real.sqrt (2*t)
  let L := P*Real.exp (-1)/T
  have hv : 0 < v := by dsimp [v]; omega
  have hqh : q≤h := by omega
  have hh : 0 < h := hq.trans_le hqh
  have hEq : q+v=h := Nat.add_sub_of_le hqh
  have hq₀ : 0<P := kacLogDerivativePeak_pos _
  have hh₀ : 0<Q := kacLogDerivativePeak_pos _
  have hT : 0<T := by unfold T; positivity
  have hN : 0<N := by
    have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
    unfold N
    positivity
  have hf : 0<(v.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hL : 0<L := div_pos (mul_pos hq₀ (Real.exp_pos _)) hT
  have hS : L ≤ t^q*S := peak_div_sqrt_le_pow_mul_kacLogDerivativeScale ht ht₁ q F hF
  have hS₀ : 0<S := pos_of_mul_pos_right (hL.trans_le hS) (pow_nonneg ht.le _)
  have hQ : Q≤(2:ℝ)^h*P*(v.factorial:ℝ) := by
    have h := kacLogDerivativePeak_add_le_two_pow_mul q v hq hv
    rw [hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (kacLogDerivativePeak_le_factorial hv) (by positivity))
  have hratio : Q/((v.factorial:ℝ)*P)≤(2:ℝ)^h := by
    apply (div_le_iff₀ (mul_pos hf hq₀)).mpr
    exact hQ.trans_eq (by ring)
  have hpow : ((1/64:ℝ)^v)≤(1/8:ℝ)^h := by
    rw [show (1/64:ℝ)=(1/8:ℝ)^2 by norm_num,←pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [v]; omega)
  have hNT : N*T=4*Real.sqrt (h:ℝ) := by
    unfold N T
    rw [←Real.sqrt_mul' _ (show 0≤2*t by positivity)]
    rw [show (8*(h:ℝ)/t)*(2*t)=16*(h:ℝ) by field_simp [ht.ne']; ring]
    rw [Real.sqrt_mul (by norm_num : 0≤(16:ℝ))]
    norm_num
  have hscale : t^h=t^q*t^v := by rw [←pow_add,hEq]
  change (N*Q/t^h)*(t/64)^v/(v.factorial:ℝ)/S≤_
  calc
    _ = (N*Q*(1/64:ℝ)^v/(v.factorial:ℝ))/(t^q*S) := by
      rw [hscale,div_pow,one_div,inv_pow]
      have htq : t^q≠0 := pow_ne_zero _ ht.ne'
      have htv : t^v≠0 := pow_ne_zero _ ht.ne'
      field_simp [htq,htv,hS₀.ne',hf.ne']
    _ ≤ (N*Q*(1/64:ℝ)^v/(v.factorial:ℝ))/L :=
      div_le_div_of_nonneg_left (by positivity) hL hS
    _ = (N*T*Real.exp 1)*((1/64:ℝ)^v)*(Q/((v.factorial:ℝ)*P)) := by
      unfold L
      rw [Real.exp_neg]
      field_simp [hq₀.ne',hT.ne',hf.ne',(Real.exp_pos 1).ne']
    _ ≤ (N*T*Real.exp 1)*((1/8:ℝ)^h)*((2:ℝ)^h) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hratio
        (by positivity) (by positivity)
    _ = _ := by
      rw [hNT,show (4*Real.sqrt (h:ℝ)*Real.exp 1)*((1/8:ℝ)^h)*(2:ℝ)^h =
        (4*Real.exp 1*Real.sqrt (h:ℝ))*((1/8:ℝ)^h*(2:ℝ)^h) by ring,←mul_pow]
      norm_num

theorem eventually_shortIntervalJet_gain_le :
    ∀ᶠ h : ℕ in atTop, 2*Real.exp ((h:ℝ)/4)*
      ((4*Real.exp 1*Real.sqrt (h:ℝ))*((1/4:ℝ)^h)) ≤ Real.exp (-(h:ℝ)/4) := by
  have hExp : (1/4:ℝ)≤Real.exp (-1) := by
    rw [Real.exp_neg]
    have hh : Real.exp 1≤(4:ℝ) := by linarith only [Real.exp_one_lt_d9]
    simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0:ℝ)<4) (Real.exp_pos 1)).mpr hh
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (1/2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun h : ℕ => (8*Real.exp 1)*
      (Real.sqrt (h:ℝ)*Real.exp (-(1/2:ℝ)*(h:ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow,mul_zero] using hT.const_mul (8*Real.exp 1)
  filter_upwards [hC.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))] with h hh
  have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hExp h)
    (show 0≤2*Real.exp ((h:ℝ)/4)*(4*Real.exp 1*Real.sqrt (h:ℝ)) by positivity)
  calc
    _ = (2*Real.exp ((h:ℝ)/4)*(4*Real.exp 1*Real.sqrt (h:ℝ)))*((1/4:ℝ)^h) := by ring
    _ ≤ _ := H
    _ ≤ _ := by
        rw [←Real.exp_nat_mul]
        have hf : (2*Real.exp ((h:ℝ)/4)*(4*Real.exp 1*Real.sqrt (h:ℝ)))*
            Real.exp ((h:ℝ)*(-1)) =
            ((8*Real.exp 1)*(Real.sqrt (h:ℝ)*Real.exp (-(1/2:ℝ)*(h:ℝ))))*Real.exp (-(h:ℝ)/4) := by
          calc
            _ = (8*Real.exp 1*Real.sqrt (h:ℝ))*(Real.exp ((h:ℝ)/4)*Real.exp ((h:ℝ)*(-1))) := by ring
            _ = (8*Real.exp 1*Real.sqrt (h:ℝ))*
                (Real.exp (-(1/2:ℝ)*(h:ℝ))*Real.exp (-(h:ℝ)/4)) := by
              rw [←Real.exp_add,←Real.exp_add]
              congr 1
              apply congrArg Real.exp
              ring
            _ = _ := by ring
        rw [hf]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

end KacLimitSet2611

