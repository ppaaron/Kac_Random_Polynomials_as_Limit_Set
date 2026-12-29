import KacLimitSet2611.KacMainWindowScales

/-! A separated-cell bound with exponentially small tolerances is summable
even after the covariance factor grows with the number of cells selected. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacMainTolerance (κ : ℝ) (n : ℕ) : ℝ :=
  2*Real.exp (-kacMainWindowStart κ n)

noncomputable def kacMainBadCellThreshold (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈ε*(Real.log (n:ℝ))^((1:ℝ)/4)⌉₊

theorem kacMainTolerance_pos (κ : ℝ) (n : ℕ) : 0 < kacMainTolerance κ n :=
  mul_pos (by norm_num) (Real.exp_pos _)

theorem eventually_kacMainTolerance_le_one {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, kacMainTolerance κ n ≤ 1 := by
  filter_upwards [(tendsto_kacMainWindowStart_atTop hκ).eventually
    (eventually_ge_atTop (Real.log 2))] with n hn
  have h := Real.exp_le_exp.mpr (neg_le_neg hn)
  rw [show Real.exp (-Real.log 2)=(2:ℝ)⁻¹ by rw [Real.exp_neg,Real.exp_log (by norm_num)]] at h
  unfold kacMainTolerance
  linarith only [h]

theorem log_degree_succ_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n:ℝ)+1) ≤ 2*Real.log (n:ℝ) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
    nlinarith only [h,mul_nonneg (show 0 ≤ (n:ℝ)-2 from sub_nonneg.mpr h)
      (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
  calc
    _ ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) hsq
    _ = _ := by rw [Real.log_pow]; norm_num

theorem eventually_main_badCellTail_le {κ ε C D : ℝ}
    (hκ : (3:ℝ)/4 < κ) (hε : 0 < ε) (hC : 0 < C) (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (C*(Real.log (n:ℝ))^2*kacMainTolerance κ n)^(kacMainBadCellThreshold ε n) *
        D^((kacMainBadCellThreshold ε n)^2) ≤ (((n:ℝ)+1)^3)⁻¹ := by
  let L (n : ℕ) := Real.log (n:ℝ)
  let K := |Real.log (2*C)| + 8 + (ε+1)*Real.log D
  have hp (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n : ℕ => (L n)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_log_natCast_atTop
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (hp (κ-1/4) (by linarith only [hκ])).eventually (eventually_ge_atTop (2*K)),
    (hp (κ-3/4) (sub_pos.mpr hκ)).eventually (eventually_ge_atTop (12/ε)),
    eventually_ge_atTop (2:ℕ)] with n hL hK hE hn
  let T := L n
  let k := kacMainBadCellThreshold ε n
  let Q := T^((1:ℝ)/4)
  let U := T^κ
  let b := C*T^2*kacMainTolerance κ n
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one hL
  have hQ : 1 ≤ Q := Real.one_le_rpow hL (by norm_num)
  have hQ' : 0 ≤ Q := zero_le_one.trans hQ
  have hU : 0 ≤ U := Real.rpow_nonneg hT.le _
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hD₁ : 0 ≤ Real.log D := Real.log_nonneg hD
  have hklo : ε*Q ≤ (k:ℝ) := Nat.le_ceil _
  have hkhi : (k:ℝ) ≤ (ε+1)*Q := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ ε*Q from mul_nonneg hε.le hQ')
    change (k:ℝ) < ε*Q+1 at h
    linarith only [h,hQ]
  have hlogT : Real.log T ≤ 4*Q := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Q from zero_lt_one.trans_le hQ)
    dsimp only [Q] at h
    rw [Real.log_rpow hT] at h
    linarith only [h]
  have hmult : Q*T^(κ-1/4)=U := by
    dsimp only [Q,U]
    rw [←Real.rpow_add hT]
    congr 1
    ring
  have hlogB : Real.log (b*D^k) ≤ -U/2 := by
    have hb : 0 < b := mul_pos (mul_pos hC (pow_pos hT _)) (kacMainTolerance_pos _ _)
    have h₂C : 0 < 2*C := mul_pos (by norm_num) hC
    have hlogC : Real.log (2*C) ≤ |Real.log (2*C)| * Q := by
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hQ)
    have he : b = (2*C)*T^2*Real.exp (-U) := by
      unfold b kacMainTolerance
      change C*T^2*(2*Real.exp (-U))=_
      ring
    have hK' : K*Q ≤ U/2 := by
      have h := mul_le_mul_of_nonneg_left hK hQ'
      change Q*(2*K) ≤ Q*T^(κ-1/4) at h
      rw [hmult] at h
      linarith only [h]
    rw [Real.log_mul hb.ne' (pow_ne_zero _ hD₀.ne'),he,
      Real.log_mul (mul_ne_zero h₂C.ne' (pow_ne_zero _ hT.ne')) (Real.exp_ne_zero _),
      Real.log_mul h₂C.ne' (pow_ne_zero _ hT.ne'),Real.log_exp,Real.log_pow,Real.log_pow]
    have h := mul_le_mul_of_nonneg_right hkhi hD₁
    dsimp only [K] at hK'
    nlinarith only [hK',hlogC,hlogT,h]
  have hkt : 12*T ≤ (k:ℝ)*U := by
    have h := mul_le_mul_of_nonneg_right hklo hU
    have hm : Q*U = T*T^(κ-3/4) := by
      unfold Q U
      calc
        _ = T^(1+(κ-3/4)) := by rw [←Real.rpow_add hT]; congr 1; ring
        _ = _ := by rw [Real.rpow_add hT,Real.rpow_one]
    have h' := (div_le_iff₀ hε).mp hE
    change 12 ≤ T^(κ-3/4)*ε at h'
    have h'' := mul_le_mul_of_nonneg_left h' hT.le
    calc
      _ ≤ T*(T^(κ-3/4)*ε) := by simpa only [mul_comm 12 T] using h''
      _ = (ε*Q)*U := by rw [mul_assoc,hm]; ring
      _ ≤ _ := h
  have hb₀ : 0 < b*D^k := by unfold b; positivity [kacMainTolerance_pos κ n]
  have hb := (Real.log_le_iff_le_exp hb₀).mp hlogB
  have hN : 0 < (n:ℝ)+1 := by positivity
  change b^k*D^(k^2) ≤ _
  calc
    _ = (b*D^k)^k := by rw [mul_pow b (D^k),←pow_mul,pow_two]
    _ ≤ (Real.exp (-U/2))^k := pow_le_pow_left₀ hb₀.le hb _
    _ = Real.exp ((k:ℝ)*(-U/2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(3*Real.log ((n:ℝ)+1))) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hkt,log_degree_succ_le_two_log hn]
    _ = _ := by
      rw [Real.exp_neg,show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hN]

end KacLimitSet2611
