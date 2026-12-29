import KacLimitSet2611.KacBlockVarianceRates

/-! Polynomially growing blocks give a uniform polynomial saving at the
full horizon, suitable for the Gaussian endpoint and forward comparisons. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem eventually_powerBlock_interval_error_le {C : ℝ} (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, y≤n →
      C*((kacPowerBlockLength n:ℝ)*kacCouplingLog n) +
        C*Real.sqrt (kacCouplingLog n* growingBlockIntervalVariance kacPowerBlockLength
          (1-1/256) n (kacCouplingCutoff n) x y) ≤ (n:ℝ)^(1/2-1/65536:ℝ) := by
  let d := kacPowerBlockLength
  let u := kacCouplingCutoff
  let ℓ := kacCouplingLog
  let η : ℝ := 1/65536
  have hη : 0<η := by norm_num [η]
  have hStart := eventually_growingBlockStart_kacCouplingCutoff_le_sqrt (d:=d) kacPowerBlockLength_le_succ
  have hLog := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (((isLittleO_log_rpow_atTop hη).const_mul_left (16*C)).bound one_pos)
  filter_upwards [hStart,hLog,eventually_ge_atTop (2:ℕ),
    tendsto_kacCouplingLog_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with n hs hLg hn hL₁ x y hy
  let X := (n:ℝ)
  let L := ℓ n
  let Q := (d (u n):ℝ)^(-1/256:ℝ)
  have hN : 0<X := Nat.cast_pos.mpr (by omega)
  have hN₁ : 1≤X := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hL : 0≤L := (kacCouplingLog_pos n).le
  have hLog' : 8*C*L ≤ X^η := by
    change ‖16*C*Real.log X‖≤1*‖X^η‖ at hLg
    have hNpow : 0≤X^η := Real.rpow_nonneg hN.le _
    simp only [Real.norm_eq_abs,abs_of_nonneg hNpow,one_mul] at hLg
    have he := mul_le_mul_of_nonneg_left (log_nat_add_two_le_two_log hn)
      (by positivity : 0≤8*C)
    have hi := (le_abs_self (16*C*Real.log X)).trans hLg
    change 8*C*L≤_
    nlinarith only [he,hi]
  have hq : Q≤X^(-1/8192:ℝ) := calc
    _ ≤ (X^(1/32:ℝ))^(-1/256:ℝ) := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hN _) (kacPowerBlockLength_bounds n).1 (by norm_num)
    _ = _ := by rw [←Real.rpow_mul hN.le]; norm_num
  have hd : (d n:ℝ)≤2*X := by
    have h : (d n:ℝ)≤((n+1:ℕ):ℝ) := Nat.cast_le.mpr (kacPowerBlockLength_le_succ n)
    push_cast at h
    linarith only [h,hN₁]
  have hd' : (d n:ℝ)≤4*X^(1/4:ℝ) := calc
    _ ≤ 2*(X+1)^(1/4:ℝ) := (kacPowerBlockLength_bounds n).2
    _ ≤ 2*(2*X)^(1/4:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith only [hN₁]) (by norm_num)) (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hN.le]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by norm_num : (1/4:ℝ)≤1)
      rw [Real.rpow_one] at h
      nlinarith only [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN.le (1/4:ℝ))]
  have hVar := growingBlockIntervalVariance_le_global (r:=(1:ℝ)-1/256) (x:=x) hy hs
  have hVar' : growingBlockIntervalVariance d (1-1/256) n (u n) x y≤4*X^(1-1/8192:ℝ) := by
    have h₁ : Real.sqrt X≤X^(1-1/8192:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
    have h₂ : (X+(d n:ℝ))*Q ≤ 3*X^(1-1/8192:ℝ) := calc
      _ ≤ (3*X)*X^(-1/8192:ℝ) := mul_le_mul (by linarith only [hd]) hq
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = _ := by
        rw [mul_assoc,show X*X^(-1/8192:ℝ)=X^(1-1/8192:ℝ) by
          calc
            _ = X^(1:ℝ)*X^(-1/8192:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [←Real.rpow_add hN]; congr 1; ring]
    simp only [show ((1:ℝ)-1/256)-1 = -1/256 by norm_num] at hVar
    change _ ≤ Real.sqrt X + (X+(d n:ℝ))*Q at hVar
    exact hVar.trans (by linarith only [h₁,h₂])
  have hsqrt : Real.sqrt (L*growingBlockIntervalVariance d (1-1/256) n (u n) x y)≤
      (2*L)*X^(1/2-1/16384:ℝ) := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVar' hL)).trans
    rw [show L*(4*X^(1-1/8192:ℝ))=4*(L*X^(1-1/8192:ℝ)) by ring,
      Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),Real.sqrt_mul hL,
      Real.sqrt_eq_rpow (x:=X^(1-1/8192:ℝ)),←Real.rpow_mul hN.le]
    have he : ((1:ℝ)-1/8192)*(1/2) = 1/2-1/16384 := by norm_num
    rw [he,show Real.sqrt (4:ℝ)=2 by norm_num]
    have hL' : Real.sqrt L ≤ L := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨hL,?_⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr hL₁) hL]
    have h := mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg hN.le (1/2-1/16384))
    nlinarith only [h]
  have h₁ : C*((d n:ℝ)*L)≤(1/2)*X^(1/2-η) := calc
    _ ≤ C*((4*X^(1/4:ℝ))*L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hL) hC.le
    _ = (1/2)*((8*C*L)*X^(1/4:ℝ)) := by ring
    _ ≤ (1/2)*(X^η*X^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLog' (Real.rpow_nonneg hN.le _)) (by norm_num)
    _ ≤ _ := by
      rw [← Real.rpow_add hN]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [η])) (by norm_num)
  have h₂ : C*Real.sqrt (L*growingBlockIntervalVariance d (1-1/256) n (u n) x y)≤
      (1/2)*X^(1/2-η) := calc
    _ ≤ C*((2*L)*X^(1/2-1/16384:ℝ)) := mul_le_mul_of_nonneg_left hsqrt hC.le
    _ ≤ (1/2)*((8*C*L)*X^(1/2-1/16384:ℝ)) := by
      have h := mul_le_mul_of_nonneg_right (show 2*C*L≤(1/2)*(8*C*L) by nlinarith only [mul_nonneg hC.le hL])
        (Real.rpow_nonneg hN.le (1/2-1/16384))
      nlinarith only [h]
    _ ≤ (1/2)*(X^η*X^(1/2-1/16384:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLog' (Real.rpow_nonneg hN.le _)) (by norm_num)
    _ ≤ _ := by
      rw [←Real.rpow_add hN]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [η])) (by norm_num)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end KacLimitSet2611

