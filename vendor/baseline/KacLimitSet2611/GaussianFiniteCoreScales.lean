import KacLimitSet2611.GaussianBlockScales
import KacLimitSet2611.GaussianDegreePressureUpper
import KacLimitSet2611.GaussianRestartError
import KacLimitSet2611.TruncatedSeriesBounds

/-! The truncated series is superpolynomially close on a core window
whose length is asymptotic to log n. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianFiniteCoreEndpoint (n : ℕ) : ℝ :=
  Real.log (n:ℝ)/2-Real.log (Real.log (n:ℝ))

def gaussianFiniteCoreMesh (n : ℕ) : ℕ := (n+1)^16

noncomputable def gaussianFiniteCoreMargin (n : ℕ) : ℝ := (((n:ℝ)+1)^40)⁻¹

theorem tendsto_gaussianFiniteCoreEndpoint_div_log :
    Tendsto (fun n : ℕ => gaussianFiniteCoreEndpoint n/Real.log (n:ℝ)) atTop (𝓝 (1/2)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := (tendsto_const_nhds (x := (1/2:ℝ))).sub (hlog.comp tendsto_log_natCast_atTop)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply,gaussianFiniteCoreEndpoint]
  rw [sub_div,show Real.log (n:ℝ)/2/Real.log (n:ℝ)=1/2 by field_simp [hn.ne']]

theorem tendsto_gaussianFiniteCoreLength_atTop :
    Tendsto (fun n => 2*gaussianFiniteCoreEndpoint n) atTop atTop := by
  apply tendsto_bilateral_window_length_atTop
  have h := tendsto_gaussianFiniteCoreEndpoint_div_log.const_mul 2
  norm_num at h
  simpa only [←mul_div_assoc] using h

theorem eventually_gaussianFiniteCoreLength_bounds :
    ∀ᶠ n : ℕ in atTop, 1 ≤ 2*gaussianFiniteCoreEndpoint n ∧
      2*gaussianFiniteCoreEndpoint n ≤ Real.log (n:ℝ) := by
  filter_upwards [tendsto_gaussianFiniteCoreLength_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 1)] with n hn hlog
  exact ⟨hn,by unfold gaussianFiniteCoreEndpoint; linarith [Real.log_nonneg hlog]⟩

theorem eventually_gaussianFiniteCore_truncation_error :
    ∀ᶠ n : ℕ in atTop, ∀ ξ : ℕ → ℝ,
      (∀ j, |ξ j|≤((n:ℝ)+1)*((j:ℝ)+1)) →
      ∀ t : ℝ, |t| ≤ gaussianFiniteCoreEndpoint n →
        |(Real.cosh t)⁻¹*gaussianPowerSeries ξ (Real.tanh t)-
          (Real.cosh t)⁻¹*kacEval ξ n (Real.tanh t)| ≤ gaussianFiniteCoreMargin n := by
  filter_upwards [eventually_gaussianFiniteCoreLength_bounds,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (88:ℝ)),
    eventually_ge_atTop (2:ℕ)] with n hn hlog hn₂ ξ hξ t ht
  let b := gaussianFiniteCoreEndpoint n
  let v := Real.exp (-2*b)
  let r := 1-v
  let N := (n:ℝ)+1
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hN : 0<N := by dsimp only [N]; positivity
  have hv : 0<v := Real.exp_pos _
  have hlog₀ : 0<Real.log (n:ℝ) := by linarith only [hlog]
  have hr : 0≤r := by
    unfold r v
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hn.1]))
  have hr₁ : r<1 := sub_lt_self _ hv
  have hvEq : v=(Real.log (n:ℝ))^2/n := by
    unfold v b gaussianFiniteCoreEndpoint
    rw [show -2*(Real.log (n:ℝ)/2-Real.log (Real.log (n:ℝ))) =
      (Real.log (Real.log (n:ℝ))+Real.log (Real.log (n:ℝ)))-Real.log (n:ℝ) by ring,
      Real.exp_sub,Real.exp_add,Real.exp_log hlog₀,Real.exp_log hn',pow_two]
  have hInv : (1-r)⁻¹≤N := by
    rw [show 1-r=v by dsimp only [r]; ring]
    change (Real.exp (-2*b))⁻¹≤_
    rw [←Real.exp_neg,show -(-2*b)=2*b by ring]
    exact (Real.exp_le_exp.mpr hn.2).trans (by rw [Real.exp_log hn']; dsimp only [N]; linarith)
  have hlf : Real.log N≤2*Real.log (n:ℝ) := by
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn₂
    have he : N≤(n:ℝ)^2 := by
      dsimp only [N]
      nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hn2)]
    have h := Real.log_le_log hN he
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hp : r^(n+1) ≤ (N^44)⁻¹ := by
    calc
      _ ≤ (Real.exp (-v))^(n+1) :=
        pow_le_pow_left₀ hr (by unfold r; linarith [Real.add_one_le_exp (-v)]) _
      _ = Real.exp ((-v)*N) := by rw [←Real.exp_nat_mul]; congr 1; simp [N]; ring
      _ ≤ Real.exp (-(Real.log (n:ℝ))^2) := by
        apply Real.exp_le_exp.mpr
        have h : v*(n:ℝ)=(Real.log (n:ℝ))^2 := by rw [hvEq,div_mul_cancel₀ _ hn'.ne']
        dsimp only [N]
        nlinarith only [h,hv.le]
      _ ≤ Real.exp (-(44*Real.log N)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hlog hlog₀.le
        linarith only [h,hlf]
      _ = _ := by
        have he := Real.exp_nat_mul (x := Real.log N) (n := 44)
        rw [Real.exp_log hN] at he
        rw [Real.exp_neg]
        exact congrArg Inv.inv (by simpa only [Nat.cast_ofNat] using he)
  have hmass : ((n:ℝ)+2)/(1-r)+r/(1-r)^2 ≤ 3*N^2 := by
    have hM₁ : ((n:ℝ)+2)/(1-r)≤2*N^2 := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ (2*N)*N := mul_le_mul (by dsimp only [N]; linarith) hInv (inv_nonneg.mpr (sub_nonneg.mpr hr₁.le))
          (by positivity : 0≤2*N)
        _ = _ := by ring
    have hM₂ : r/(1-r)^2 ≤ N^2 := by
      rw [div_eq_mul_inv,←inv_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) hr₁.le).trans
        (pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)) hInv _)
    linarith only [hM₁,hM₂]
  have hbound := abs_powerSeries_sub_kacEval_le ξ n hN.le hr hr₁ (abs_tanh_le_one_sub_exp ht) hξ
  rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos t).le)]
  calc
    _ ≤ |gaussianPowerSeries ξ (Real.tanh t)-kacEval ξ n (Real.tanh t)| :=
      mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_cosh t))
    _ ≤ N*r^(n+1)*(((n:ℝ)+2)/(1-r)+r/(1-r)^2) := hbound
    _ ≤ N*(N^44)⁻¹*(3*N^2) := mul_le_mul (mul_le_mul_of_nonneg_left hp hN.le) hmass
      (add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hr₁.le)) (div_nonneg hr (sq_nonneg _)))
      (by positivity)
    _ = 3/N^41 := by field_simp [hN.ne']
    _ ≤ gaussianFiniteCoreMargin n := by
      change 3/N^41 ≤ (N^40)⁻¹
      rw [pow_succ,div_eq_mul_inv,mul_inv_rev]
      calc
        _ = (3*N⁻¹)*(N^40)⁻¹ := by ring
        _ ≤ _ := by
          conv_rhs => rw [←one_mul ((N^40)⁻¹)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [←div_eq_mul_inv,div_le_one hN]
          have h : (2:ℝ)≤n := by exact_mod_cast hn₂
          dsimp only [N]
          linarith

end KacLimitSet2611
