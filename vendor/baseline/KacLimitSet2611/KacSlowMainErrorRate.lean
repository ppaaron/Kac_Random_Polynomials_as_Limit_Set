import KacLimitSet2611.KacBilateralBlockRates
import KacLimitSet2611.KacMainWindowScales

/-! The slow-block terminal error is small enough on the full reciprocal
main window with starting exponent 15/16. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

private theorem eventually_scaled_rpow_le {p q A B : ℝ} (hpq : p<q) (hB : 0<B) :
    ∀ᶠ x : ℝ in atTop, A*x^p≤B*x^q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually (eventually_ge_atTop (A/B)),
    eventually_ge_atTop (1:ℝ)] with x hx hx₁
  have hp : 0<x := zero_lt_one.trans_le hx₁
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hB).mp hx) (Real.rpow_nonneg hp.le p)
  calc
    _ ≤ (x^(q-p)*B)*x^p := h
    _ = B*(x^(q-p)*x^p) := by ring
    _ = _ := by rw [←Real.rpow_add hp]; congr 2; ring

theorem eventually_slowBlock_mainWindow_error_le :
    ∀ᶠ n : ℕ in atTop,
      14*kacSlowReverseAdditive n*Real.exp (-kacMainWindowStart (15/16) n)+280*kacSlowReverseRelative n <
        Real.exp (-kacMainWindowStart (27/32) n) := by
  have hlog := tendsto_log_natCast_atTop
  have h₁ := hlog.eventually (eventually_scaled_rpow_le (A:=4) (B:=1/4)
    (show (7/8:ℝ)<15/16 by norm_num) (by norm_num))
  have h₂ := hlog.eventually (eventually_scaled_rpow_le (A:=1) (B:=1/4)
    (show (27/32:ℝ)<15/16 by norm_num) (by norm_num))
  have h₃ := hlog.eventually (eventually_scaled_rpow_le (A:=Real.log 112) (B:=1/2)
    (show (0:ℝ)<15/16 by norm_num) (by norm_num))
  have h₄ := hlog.eventually (eventually_scaled_rpow_le (A:=1) (B:=1/65536)
    (show (27/32:ℝ)<7/8 by norm_num) (by norm_num))
  have h₅ := hlog.eventually (eventually_scaled_rpow_le (A:=Real.log 2240) (B:=1/65536)
    (show (0:ℝ)<7/8 by norm_num) (by norm_num))
  filter_upwards [h₁,h₂,h₃,h₄,h₅,eventually_ge_atTop (3:ℕ)] with n h₁ h₂ h₃ h₄ h₅ hn
  let N := (n:ℝ)
  let x := Real.log N
  let W := x^(15/16:ℝ)
  let V := x^(7/8:ℝ)
  let K := x^(27/32:ℝ)
  let j := (n+1)/2
  have hN₃ : 3≤N := by
    change (3:ℝ)≤(n:ℝ)
    exact_mod_cast hn
  have hN : 0<N := by linarith only [hN₃]
  have hx : 0≤x := Real.log_natCast_nonneg _
  have htwo : (2:ℝ)^(7/8:ℝ)≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (7/8:ℝ)≤1)
  have hhi : kacCouplingLog (n+1)≤2*x := by
    have h := Real.log_le_log (show 0<N+3 by positivity)
      (show N+3≤N^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr hN₃) hN.le,hN₃])
    rw [Real.log_pow] at h
    simp only [kacCouplingLog,Nat.cast_add,Nat.cast_one,show (1:ℝ)+2=3 by norm_num,add_assoc]
    exact h
  have hlo : x/2≤kacCouplingLog j := by
    have hj' : n≤2*j+1 := by unfold j; omega
    have hj : N≤2*(j:ℝ)+1 := by
      have hh : (n:ℝ)≤((2*j+1:ℕ):ℝ) := Nat.cast_le.mpr hj'
      push_cast at hh
      exact hh
    have hp : N≤((j:ℝ)+2)^2 := by nlinarith only [hj,sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
    have h := Real.log_le_log hN hp
    rw [Real.log_pow] at h
    change x≤(↑(2:ℕ):ℝ)*kacCouplingLog j at h
    norm_num at h
    linarith only [h]
  have hHi : (kacCouplingLog (n+1))^(7/8:ℝ)≤2*V := calc
    _ ≤ (2*x)^(7/8:ℝ) := Real.rpow_le_rpow (kacCouplingLog_pos _).le hhi (by norm_num)
    _ = (2:ℝ)^(7/8:ℝ)*V := Real.mul_rpow (by norm_num) hx
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hx _)
  have hLo : V/2≤(kacCouplingLog j)^(7/8:ℝ) := calc
    _ ≤ V/(2:ℝ)^(7/8:ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx _) (Real.rpow_pos_of_pos (by norm_num) _) htwo
    _ = (x/2)^(7/8:ℝ) := (Real.div_rpow hx (by norm_num : 0≤(2:ℝ)) _).symm
    _ ≤ _ := Real.rpow_le_rpow (div_nonneg hx (by norm_num)) hlo (by norm_num)
  change 4*V≤(1/4)*W at h₁
  change 1*K≤(1/4)*W at h₂
  change Real.log 112*x^(0:ℝ)≤(1/2)*W at h₃
  change 1*K≤(1/65536)*V at h₄
  change Real.log 2240*x^(0:ℝ)≤(1/65536)*V at h₅
  simp only [Real.rpow_zero,mul_one] at h₃ h₅
  have ha : 14*kacSlowReverseAdditive n*Real.exp (-W)≤(1/4)*Real.exp (-K) := calc
    _ ≤ (28:ℝ)*Real.exp (4*V-W) := by
      unfold kacSlowReverseAdditive
      rw [show 14*(2*Real.exp (2*(kacCouplingLog (n+1))^(7/8:ℝ)))*Real.exp (-W) =
        28*(Real.exp (2*(kacCouplingLog (n+1))^(7/8:ℝ))*Real.exp (-W)) by ring,
        ←Real.exp_add,←sub_eq_add_neg]
      have h := Real.exp_le_exp.mpr (show 2*(kacCouplingLog (n+1))^(7/8:ℝ)-W≤4*V-W by linarith only [hHi])
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (1/4)*Real.exp (Real.log 112+(4*V-W)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<112)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₁,h₂,h₃])) (by norm_num)
  have hb : 280*kacSlowReverseRelative n≤(1/4)*Real.exp (-K) := calc
    _ ≤ (560:ℝ)*Real.exp (-V/32768) := by
      unfold kacSlowReverseRelative
      have h := Real.exp_le_exp.mpr (show -(kacCouplingLog j)^(7/8:ℝ)/16384≤-V/32768 by linarith only [hLo])
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤(560:ℝ) by norm_num)]
    _ = (1/4)*Real.exp (Real.log 2240+(-V/32768)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2240)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₄,h₅])) (by norm_num)
  change 14*kacSlowReverseAdditive n*Real.exp (-W)+280*kacSlowReverseRelative n < Real.exp (-K)
  linarith only [ha,hb,Real.exp_pos (-K)]

end KacLimitSet2611

