import KacLimitSet2611.KacMainWindowScales

/-! Both edges of the main window move by a vanishing amount when the
degree increases by one. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

private theorem abs_rpow_sub_le {r x y : ℝ} (hr₀ : 0≤r) (hr₁ : r≤1)
    (hx : 1≤x) (hy : 1≤y) :
    |x^r-y^r|≤|x-y| := by
  have hd {u : ℝ} (hu : u∈Ici (1:ℝ)) :
      HasDerivAt (fun v : ℝ => v^r) (r*u^(r-1)) u := by
    exact Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le hu).ne')
  have hbound {u : ℝ} (hu : u∈Ici (1:ℝ)) :
      ‖deriv (fun v : ℝ => v^r) u‖≤1 := by
    have hu₀ : 0≤u := zero_le_one.trans hu
    rw [(hd hu).deriv,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr₀ (Real.rpow_nonneg hu₀ _))]
    exact (mul_le_of_le_one_right hr₀ (Real.rpow_le_one_of_one_le_of_nonpos hu (sub_nonpos.mpr hr₁))).trans hr₁
  simpa only [Real.norm_eq_abs,one_mul] using (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hu => (hd hu).differentiableAt) (fun _ hu => hbound hu) hy hx

private theorem abs_log_sub_le {x y : ℝ} (hx : 1≤x) (hy : 1≤y) :
    |Real.log x-Real.log y|≤|x-y| := by
  have hd {u : ℝ} (hu : u∈Ici (1:ℝ)) :
      HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (zero_lt_one.trans_le hu).ne'
  have hbound {u : ℝ} (hu : u∈Ici (1:ℝ)) : ‖deriv Real.log u‖≤1 := by
    rw [(hd hu).deriv,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hu))]
    exact inv_le_one_of_one_le₀ hu
  simpa only [Real.norm_eq_abs,one_mul] using (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hu => (hd hu).differentiableAt) (fun _ hu => hbound hu) hy hx

theorem tendsto_log_degree_increment :
    Tendsto (fun n : ℕ => Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_add,Nat.cast_one] using Real.tendsto_log_nat_add_one_sub_log

theorem tendsto_log_succ_div_log :
    Tendsto (fun n : ℕ => Real.log ((n+1:ℕ):ℝ)/Real.log (n:ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add
    (tendsto_log_degree_increment.div_atTop tendsto_log_natCast_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with n hn
  change 1+(Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ))/Real.log (n:ℝ)=_
  field_simp [hn.ne']
  ring

theorem tendsto_abs_kacMainWindowStart_increment {β : ℝ} (hβ₀ : 0≤β) (hβ₁ : β≤1) :
    Tendsto (fun n : ℕ => |kacMainWindowStart β (n+1)-kacMainWindowStart β n|) atTop (𝓝 0) := by
  have hL := tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [abs_zero] using tendsto_log_degree_increment.abs)
  · exact Eventually.of_forall (fun _ => abs_nonneg _)
  · filter_upwards [hL,(tendsto_add_atTop_nat 1).eventually hL] with n hn hn'
    exact abs_rpow_sub_le hβ₀ hβ₁ hn' hn

theorem tendsto_abs_gaussianFiniteCoreEndpoint_increment :
    Tendsto (fun n : ℕ => |gaussianFiniteCoreEndpoint (n+1)-gaussianFiniteCoreEndpoint n|) atTop (𝓝 0) := by
  have hL := tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ))
  have h := tendsto_log_degree_increment.abs.const_mul (3/2:ℝ)
  rw [abs_zero,mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun _ => abs_nonneg _)
  · filter_upwards [hL,(tendsto_add_atTop_nat 1).eventually hL] with n hn hn'
    let x := Real.log ((n+1:ℕ):ℝ)
    let y := Real.log (n:ℝ)
    have hb := abs_log_sub_le (show 1≤x from hn') (show 1≤y from hn)
    change |x/2-Real.log x-(y/2-Real.log y)|≤3/2*|x-y|
    rw [show x/2-Real.log x-(y/2-Real.log y)=(x-y)/2-(Real.log x-Real.log y) by ring]
    have htri := abs_add_le ((x-y)/2) (-(Real.log x-Real.log y))
    rw [←sub_eq_add_neg,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at htri
    exact htri.trans (by linarith only [hb])

end KacLimitSet2611
