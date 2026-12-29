import KacLimitSet2611.KacMainWindowScales

/-! With a square-root number of sampling sites, the small-value term
decays stretched-exponentially in the local root count threshold. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianCellSampleCount (h : ℕ) : ℕ :=
  ⌊Real.sqrt (h:ℝ)⌋₊

private theorem tendsto_samplingLogCorrection (a b : ℝ) :
    Tendsto (fun x : ℝ => (Real.sqrt x*(a+Real.log x)+b+2*Real.log x)/x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlogS : Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
  have hA : Tendsto (fun x : ℝ => a/Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hB : Tendsto (fun x : ℝ => b/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := ((hA.add hlogS).add hB).add (hlog.const_mul 2)
  simp only [add_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hSQ : (a+Real.log x)/Real.sqrt x = (Real.sqrt x*(a+Real.log x))/x := by
    apply (div_eq_div_iff (Real.sqrt_pos.mpr hx).ne' hx.ne').mpr
    calc
      _ = (a+Real.log x)*(Real.sqrt x)^2 := by rw [Real.sq_sqrt hx.le]
      _ = _ := by ring
  rw [←add_div,hSQ,←add_div,←mul_div_assoc,←add_div]

theorem eventually_gaussian_sampleFactor_le_stretched_exp {C D q : ℝ}
    (hC : 1≤C) (hD : 0<D) (hq : 0<q) (hq₁ : q<1) :
    ∀ᶠ h : ℕ in atTop,
      let m := gaussianCellSampleCount h
      (C*((m:ℝ)+1))^(m*m)*(D*(h:ℝ)^2*q^h)^m ≤
        Real.exp (-((-Real.log q)/4)*((h:ℝ)*Real.sqrt (h:ℝ))) := by
  let γ := -Real.log q
  have hγ : 0<γ := neg_pos.mpr (Real.log_neg hq hq₁)
  have ht := (tendsto_samplingLogCorrection (Real.log C) (Real.log D)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_le_nhds (show 0<γ/2 by positivity)),
    eventually_ge_atTop (4:ℕ)] with h hh h₄
  let x := (h:ℝ)
  let u := Real.sqrt x
  let m := gaussianCellSampleCount h
  let d := C*((m:ℝ)+1)
  let v := D*x^2*q^h
  have hx₄ : 4≤x := by
    change (4:ℝ)≤(h:ℝ)
    exact_mod_cast h₄
  have hx : 0<x := by linarith only [hx₄]
  have hu : 0≤u := Real.sqrt_nonneg x
  have huu : u^2=x := Real.sq_sqrt hx.le
  have hu₂ : 2≤u := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) hu).mp
    rw [huu]
    linarith only [hx₄]
  have hm : (m:ℝ)≤u := Nat.floor_le hu
  have hmu : u/2 ≤ (m:ℝ) := by
    have hf : u < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hf,hu₂]
  have hmx : (m:ℝ)+1≤x := by
    have hu' := mul_nonneg (sub_nonneg.mpr hu₂) hu
    nlinarith only [hm,huu,hu',hu₂]
  have hd : 0<d := mul_pos (zero_lt_one.trans_le hC) (by positivity)
  have hv : 0<v := mul_pos (mul_pos hD (pow_pos hx _)) (pow_pos hq _)
  have hL : 0≤Real.log C+Real.log x :=
    add_nonneg (Real.log_nonneg hC) (Real.log_nonneg (by linarith only [hx₄]))
  have hlogd : Real.log d≤Real.log C+Real.log x := by
    unfold d
    rw [Real.log_mul (zero_lt_one.trans_le hC).ne' (by positivity)]
    exact add_le_add_right (Real.log_le_log (by positivity) hmx) _
  have hlogv : Real.log v=Real.log D+2*Real.log x+x*Real.log q := by
    unfold v
    rw [Real.log_mul (mul_pos hD (pow_pos hx _)).ne' (pow_ne_zero _ hq.ne'),
      Real.log_mul hD.ne' (pow_ne_zero _ hx.ne'),Real.log_pow,Real.log_pow]
    rfl
  have hlin : (m:ℝ)*Real.log d+Real.log v ≤ -(γ/2)*x := by
    change (u*(Real.log C+Real.log x)+Real.log D+2*Real.log x)/x ≤ γ/2 at hh
    have hh' := (div_le_iff₀ hx).mp hh
    have h := mul_le_mul hlogd hm (Nat.cast_nonneg _ : 0≤(m:ℝ)) hL
    rw [mul_comm (Real.log d),mul_comm (Real.log C+Real.log x)] at h
    rw [hlogv]
    dsimp only [γ] at hh' ⊢
    nlinarith only [h,hh']
  have hexp : Real.log (d^(m*m)*v^m) ≤ -(γ/4)*(x*u) := by
    rw [Real.log_mul (pow_ne_zero _ hd.ne') (pow_ne_zero _ hv.ne'),
      Real.log_pow,Real.log_pow,Nat.cast_mul,
      show (m:ℝ)*(m:ℝ)*Real.log d+(m:ℝ)*Real.log v =
        (m:ℝ)*((m:ℝ)*Real.log d+Real.log v) by ring]
    calc
      _ ≤ (m:ℝ)*(-(γ/2)*x) := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg _)
      _ ≤ (u/2)*(-(γ/2)*x) := mul_le_mul_of_nonpos_right hmu (by nlinarith only [mul_nonneg hγ.le hx.le])
      _ = _ := by ring
  change d^(m*m)*v^m ≤ Real.exp (-(γ/4)*(x*u))
  have hp : 0<d^(m*m)*v^m := mul_pos (pow_pos hd _) (pow_pos hv _)
  calc
    _ = Real.exp (Real.log (d^(m*m)*v^m)) := (Real.exp_log hp).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexp

end KacLimitSet2611

