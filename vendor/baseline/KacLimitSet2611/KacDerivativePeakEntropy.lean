import KacLimitSet2611.KacLogJetPeakBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Convexity of x log x bounds the cost of splitting a derivative
order into the remaining low-order jet and the Rolle iterations. -/
open Set

namespace KacLimitSet2611

theorem kacLogDerivativePeak_add_le_two_pow_mul (q v : ℕ)
    (hq : 0 < q) (hv : 0 < v) :
    kacLogDerivativePeak (q+v) ≤
      (2:ℝ)^(q+v)*kacLogDerivativePeak q*kacLogDerivativePeak v := by
  let Q := (q:ℝ)
  let V := (v:ℝ)
  have hQ : 0<Q := Nat.cast_pos.mpr hq
  have hV : 0<V := Nat.cast_pos.mpr hv
  have hH : 0<Q+V := add_pos hQ hV
  have hg := Real.convexOn_mul_log.2
    (show Q∈Ici (0:ℝ) from hQ.le) (show V∈Ici (0:ℝ) from hV.le)
    (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hg
  have hh : (Q+V)*Real.log ((Q+V)/2) ≤ Q*Real.log Q+V*Real.log V := by
    rw [show (1/2:ℝ)*Q+(1/2:ℝ)*V=(Q+V)/2 by ring] at hg
    nlinarith only [hg]
  have he := Real.exp_le_exp.mpr hh
  have h₂ : Real.exp ((Q+V)*Real.log ((Q+V)/2)) =
      ((Q+V)/2)^(q+v) := by
    rw [show Q+V=((q+v:ℕ):ℝ) by push_cast; rfl,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have h₃ : Real.exp (Q*Real.log Q+V*Real.log V)=Q^q*V^v := by
    rw [Real.exp_add,show Q=(q:ℝ) by rfl,show V=(v:ℝ) by rfl,
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hQ,Real.exp_log hV]
  rw [h₂,h₃,div_pow] at he
  have hp := (div_le_iff₀ (by positivity : 0<(2:ℝ)^(q+v))).mp he
  unfold kacLogDerivativePeak
  push_cast
  rw [neg_add,Real.exp_add]
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
  ring

theorem kacLogDerivativePeak_succ_le (q : ℕ) (hq : 0 < q) :
    kacLogDerivativePeak (q+1) ≤ ((q:ℝ)+1)*kacLogDerivativePeak q := by
  have hQ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h := Real.add_one_le_exp (1/(q:ℝ))
  have hp := pow_le_pow_left₀ (show 0≤1/(q:ℝ)+1 by positivity) h q
  rw [←Real.exp_nat_mul,show (q:ℝ)*(1/(q:ℝ))=1 by field_simp [hQ.ne']] at hp
  have he : ((q:ℝ)+1)^q ≤ (q:ℝ)^q*Real.exp 1 := by
    have h₁ : ((q:ℝ)+1)/(q:ℝ)=1/(q:ℝ)+1 := by field_simp [hQ.ne']; ring
    rw [←h₁,div_pow] at hp
    exact (div_le_iff₀ (pow_pos hQ _)).mp hp |>.trans_eq (mul_comm _ _)
  unfold kacLogDerivativePeak
  rw [Nat.cast_add,Nat.cast_one,pow_succ,neg_add,Real.exp_add]
  calc
    _ ≤ ((q:ℝ)^q*Real.exp 1)*((q:ℝ)+1)*(Real.exp (-(q:ℝ))*Real.exp (-1)) := by
      gcongr
    _ = _ := by rw [Real.exp_neg (1:ℝ)]; field_simp [(Real.exp_pos 1).ne']

end KacLimitSet2611

