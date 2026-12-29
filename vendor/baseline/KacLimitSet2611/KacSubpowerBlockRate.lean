import KacLimitSet2611.KacBlockVarianceRates

/-! The block bound on terminal intervals gives a slowly growing additive
error and an exponentially small coefficient of the square-root length. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem eventually_subpowerBlock_length_inverse_bound :
    ∀ᶠ n : ℕ in atTop, ((kacSubpowerBlockLength (kacCouplingCutoff n)):ℝ)^(-1/256:ℝ) ≤
      Real.exp (-(kacCouplingLog n)^(7/8:ℝ)/4096) := by
  filter_upwards [eventually_kacCouplingLog_cutoff_lower,
    tendsto_kacCouplingCutoff_atTop.eventually eventually_kacSubpowerBlockLength_ge_exp]
    with n hl hd
  let L := kacCouplingLog n
  let M := kacCouplingLog (kacCouplingCutoff n)
  have hL : 0≤L := (kacCouplingLog_pos _).le
  have hP : 0<(16:ℝ)^(7/8:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h₁ : (16:ℝ)^(7/8:ℝ)≤16 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤16)
        (by norm_num : (7/8:ℝ)≤1))
  have h₂ : L^(7/8:ℝ)/16 ≤ M^(7/8:ℝ) := calc
    _ ≤ L^(7/8:ℝ)/(16:ℝ)^(7/8:ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hL _) hP h₁
    _ = (L/16)^(7/8:ℝ) := (Real.div_rpow hL (by norm_num : 0≤(16:ℝ)) (7/8:ℝ)).symm
    _ ≤ _ := Real.rpow_le_rpow (div_nonneg hL (by norm_num)) hl (by norm_num)
  change ((kacSubpowerBlockLength (kacCouplingCutoff n)):ℝ)^(-1/256:ℝ) ≤
    Real.exp (-L^(7/8:ℝ)/4096)
  calc
    _ ≤ (Real.exp (M^(7/8:ℝ)))^(-1/256:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hd (by norm_num)
    _ = Real.exp (-M^(7/8:ℝ)/256) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [h₂])

theorem eventually_inverse_sqrt_le_subpowerBlock_rate :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt (n:ℝ))⁻¹ ≤ Real.exp (-(kacCouplingLog n)^(7/8:ℝ)/4096) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    tendsto_kacCouplingLog_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn hL
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_nat_add_two_le_two_log hn
  have hp : (kacCouplingLog n)^(7/8:ℝ)≤kacCouplingLog n := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (7/8:ℝ) ≤ 1))
  rw [Real.sqrt_eq_rpow,←Real.rpow_neg hN.le,Real.rpow_def_of_pos hN,Real.exp_le_exp]
  linarith only [hl,hp,hL]

theorem eventually_subpowerBlock_terminal_error_le {C : ℝ} (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, ∀ x≤n,
      C*((kacSubpowerBlockLength n:ℝ)*kacCouplingLog n) +
        C*Real.sqrt (kacCouplingLog n* growingBlockIntervalVariance kacSubpowerBlockLength
          (1-1/256) n (kacCouplingCutoff n) x n) ≤
        Real.exp (2*(kacCouplingLog n)^(7/8:ℝ)) +
          Real.exp (-(kacCouplingLog n)^(7/8:ℝ)/16384)*Real.sqrt ((n-x:ℕ):ℝ) := by
  let d := kacSubpowerBlockLength
  let u := kacCouplingCutoff
  let ℓ := kacCouplingLog
  have hStart := eventually_growingBlockStart_kacCouplingCutoff_le_sqrt
    (d:=d) (fun j => min_le_left _ _)
  have hE₁ := tendsto_kacCouplingLog_atTop.eventually
    (eventually_const_mul_le_exp_rpow (C:=4*C) (c:=1) (r:=7/8) (by positivity) zero_lt_one (by norm_num))
  have hE₂ := tendsto_kacCouplingLog_atTop.eventually
    (eventually_const_mul_le_exp_rpow (C:=3*C) (c:=1/16384) (r:=7/8)
      (by positivity) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (4:ℕ),hStart,eventually_subpowerBlock_length_inverse_bound,
    eventually_inverse_sqrt_le_subpowerBlock_rate,hE₁,hE₂,
    tendsto_kacCouplingLog_atTop.eventually (eventually_ge_atTop (1:ℝ))] with
    n hN hst hq hInv hE₁ hE₂ hL x hx
  let L := ℓ n
  let W := L^(7/8:ℝ)
  let Q := (d (u n):ℝ)^(-1/256:ℝ)
  let e := Real.exp (-W/4096)
  let z := ((n-x:ℕ):ℝ)
  have hL₀ : 0≤L := (kacCouplingLog_pos n).le
  have hW : 0≤W := Real.rpow_nonneg hL₀ _
  have hq₁ : Q≤1 := hq.trans (Real.exp_le_one_iff.mpr (by linarith only [hW]))
  have ht : Q+2/Real.sqrt (n:ℝ) ≤ 3*e := by
    change Q ≤ e at hq
    change (Real.sqrt (n:ℝ))⁻¹ ≤ e at hInv
    rw [div_eq_mul_inv]
    linarith only [hq,hInv]
  have hv := growingBlockIntervalVariance_le_terminal (d:=d) (r:=1-1/256) hN hx hst
    (by simpa only [show ((1:ℝ)-1/256)-1= -1/256 by norm_num] using hq₁)
  have hv' : growingBlockIntervalVariance d (1-1/256) n (u n) x n ≤ (d n:ℝ)+z*(3*e) := by
    refine hv.trans ?_
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [show ((1:ℝ)-1/256)-1= -1/256 by norm_num] using ht
  have h₁ : 1≤(d n:ℝ)*L := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (kacSubpowerBlockLength_pos n)) hL
  have h₂ : Real.sqrt ((d n:ℝ)*L)≤(d n:ℝ)*L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [h₁],?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0≤(d n:ℝ)*L by positivity)]
  have h₃ : Real.sqrt (3*L)≤3*L := by
    apply Real.sqrt_le_iff.mpr
    have h : 1≤3*L := by linarith only [hL]
    exact ⟨by linarith only [h],by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤3*L by positivity)]⟩
  have hvar : Real.sqrt (L*growingBlockIntervalVariance d (1-1/256) n (u n) x n) ≤
      (d n:ℝ)*L+(3*L)*Real.exp (-W/8192)*Real.sqrt z := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv' hL₀)).trans
    rw [show L*((d n:ℝ)+z*(3*e))=(d n:ℝ)*L+((3*L)*e)*z by ring]
    apply (real_sqrt_add_le_sum_sqrt (by positivity) (by positivity)).trans
    have hsqrt : Real.sqrt e = Real.exp (-W/8192) := by
      unfold e
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      ring
    rw [Real.sqrt_mul (by positivity : 0≤(3*L)*e),Real.sqrt_mul (by positivity : 0≤3*L),hsqrt]
    exact add_le_add h₂ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) (Real.sqrt_nonneg _))
  have hu : (2*C)*((d n:ℝ)*L)≤Real.exp (2*W) := calc
    _ ≤ (2*C)*((2*Real.exp W)*L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (kacSubpowerBlockLength_le_exp n) hL₀) (by positivity)
    _ = (4*C*L)*Real.exp W := by ring
    _ ≤ Real.exp W*Real.exp W :=
      mul_le_mul_of_nonneg_right (by simpa only [Function.comp_apply,one_mul] using hE₁) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have he : C*((3*L)*Real.exp (-W/8192)) ≤ Real.exp (-W/16384) := calc
    _ = (3*C*L)*Real.exp (-W/8192) := by ring
    _ ≤ Real.exp ((1/16384)*W)*Real.exp (-W/8192) := mul_le_mul_of_nonneg_right hE₂ (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring
  change C*((d n:ℝ)*L)+C*Real.sqrt (L*growingBlockIntervalVariance d (1-1/256) n (u n) x n) ≤ _
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hvar hC.le) _).trans ?_
  have hle := add_le_add hu (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg z))
  convert hle using 1
  ring

end KacLimitSet2611

