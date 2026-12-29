import KacLimitSet2611.FiniteKacEndpointCover
import KacLimitSet2611.GaussianFiniteCoreScales

/-! The boxes reach the core cutoff. Their number grows on the order
of log log n, leaving space for the coefficient block projections. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianEndpointLastBox (n : ℕ) : ℕ :=
  ⌈Real.log (4*(Real.log ((n:ℝ)+1))^2)/Real.log (4/3)⌉₊

noncomputable def gaussianEndpointSpan (n : ℕ) : ℝ :=
  (4/3:ℝ)^gaussianEndpointLastBox n

noncomputable def gaussianEndpointSamples (R n : ℕ) : ℕ :=
  R*(gaussianEndpointLastBox n+1)

noncomputable def gaussianEndpointBlockSize (R n : ℕ) : ℕ :=
  ⌊((n:ℝ)+1)/(4*(gaussianEndpointSamples R n:ℝ)*gaussianEndpointSpan n)⌋₊

theorem tendsto_log_degree_succ_atTop :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop := by
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
    tendsto_log_natCast_atTop.comp (tendsto_add_atTop_nat 1)

theorem gaussianEndpointSpan_ge_one (n : ℕ) : 1 ≤ gaussianEndpointSpan n :=
  one_le_pow₀ (by norm_num)

theorem gaussianEndpointSamples_pos {R n : ℕ} (hR : 0 < R) :
    0 < gaussianEndpointSamples R n := Nat.mul_pos hR (Nat.succ_pos _)

theorem eventually_gaussianEndpointSpan_bounds :
    ∀ᶠ n : ℕ in atTop,
      4*(Real.log ((n:ℝ)+1))^2 ≤ gaussianEndpointSpan n ∧
      gaussianEndpointSpan n ≤ 6*(Real.log ((n:ℝ)+1))^2 := by
  filter_upwards [tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn
  let X := 4*(Real.log ((n:ℝ)+1))^2
  let d := Real.log (4/3)
  have hX : 1 ≤ X := by unfold X; nlinarith [one_le_pow₀ hn (n := 2)]
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hp := Nat.le_ceil (Real.log X/d)
  have hq := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hX) hd.le)
  change _ ≤ (gaussianEndpointLastBox n:ℝ) at hp
  change (gaussianEndpointLastBox n:ℝ) < _ at hq
  have he : Real.log (gaussianEndpointSpan n)=(gaussianEndpointLastBox n:ℝ)*d := by
    rw [gaussianEndpointSpan,Real.log_pow]
  have hlow : X ≤ gaussianEndpointSpan n := by
    rw [←Real.log_le_log_iff (zero_lt_one.trans_le hX) (zero_lt_one.trans_le (gaussianEndpointSpan_ge_one n)),he]
    exact (div_le_iff₀ hd).mp hp
  have hhigh : gaussianEndpointSpan n ≤ (4/3)*X := by
    have hp' : 0 < (4/3)*X := mul_pos (by norm_num) (zero_lt_one.trans_le hX)
    rw [←Real.log_le_log_iff (zero_lt_one.trans_le (gaussianEndpointSpan_ge_one n)) hp',
      he,Real.log_mul (by norm_num : (4/3:ℝ)≠0) (zero_lt_one.trans_le hX).ne']
    have h := (lt_div_iff₀ hd).mp (show (gaussianEndpointLastBox n:ℝ)-1<Real.log X/d by linarith only [hq])
    change _ ≤ d+Real.log X
    linarith only [h]
  exact ⟨hlow,hhigh.trans (by unfold X; nlinarith [sq_nonneg (Real.log ((n:ℝ)+1))])⟩

theorem exists_eventually_gaussianEndpointBoxes_le_loglog :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (gaussianEndpointLastBox n:ℝ)+1 ≤ C*Real.log (Real.log ((n:ℝ)+1)) := by
  let d := Real.log (4/3)
  have hd : 0 < d := Real.log_pos (by norm_num)
  have h₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(Real.log 4+2)/d+2,by positivity,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_log_degree_succ_atTop).eventually
    (eventually_ge_atTop (1:ℝ)),
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hlog hx
  let x := Real.log ((n:ℝ)+1)
  have hX : 1 ≤ 4*x^2 := by nlinarith [one_le_pow₀ hx (n := 2)]
  have h := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hX) hd.le)
  change (gaussianEndpointLastBox n:ℝ) < Real.log (4*x^2)/d+1 at h
  change 1 ≤ Real.log x at hlog
  have hl : Real.log (4*x^2) = Real.log 4+2*Real.log x := by
    rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (by positivity),Real.log_pow,Nat.cast_ofNat]
  have hlog' : Real.log (4*x^2) ≤ (Real.log 4+2)*Real.log x := by
    rw [hl]
    nlinarith only [mul_le_mul_of_nonneg_left hlog h₄]
  have hh := div_le_div_of_nonneg_right hlog' hd.le
  change (gaussianEndpointLastBox n:ℝ)+1 ≤ ((Real.log 4+2)/d+2)*Real.log x
  rw [add_mul,div_mul_eq_mul_div]
  linarith only [h,hh,hlog]

private theorem one_sub_tanh_le_exp (t : ℝ) : 1-Real.tanh t ≤ 2*Real.exp (-2*t) := by
  rw [Real.tanh_eq,sub_div' (by positivity),mul_comm (2:ℝ)]
  have hpos : 0<Real.exp t+Real.exp (-t) := by positivity
  apply (div_le_iff₀ hpos).mpr
  have he : Real.exp (-2*t)*Real.exp t=Real.exp (-t) := by
    rw [←Real.exp_add]; congr 1; ring
  nlinarith only [he,mul_nonneg (Real.exp_pos (-2*t)).le (Real.exp_pos (-t)).le]

theorem eventually_gaussianEndpoint_covers_core_gap :
    ∀ᶠ n : ℕ in atTop,
      1-finiteKacEndpointScale n (gaussianEndpointLastBox n) ≤
        Real.tanh (gaussianFiniteCoreEndpoint n) := by
  filter_upwards [eventually_gaussianEndpointSpan_bounds,eventually_ge_atTop (1:ℕ),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hspan hn hln
  let b := gaussianFiniteCoreEndpoint n
  let N := (n:ℝ)+1
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hN : 0<N := by unfold N; positivity
  have hlog : Real.log (n:ℝ)≤Real.log N := Real.log_le_log hn' (by unfold N; linarith)
  have hE : Real.exp (-2*b)=(Real.log (n:ℝ))^2/n := by
    unfold b gaussianFiniteCoreEndpoint
    rw [show -2*(Real.log (n:ℝ)/2-Real.log (Real.log (n:ℝ))) =
      (Real.log (Real.log (n:ℝ))+Real.log (Real.log (n:ℝ)))-Real.log (n:ℝ) by ring,
      Real.exp_sub,Real.exp_add,Real.exp_log (by linarith only [hln]),Real.exp_log hn',pow_two]
  have hh : 1-Real.tanh b ≤ gaussianEndpointSpan n/N := by
    calc
      _ ≤ 2*Real.exp (-2*b) := one_sub_tanh_le_exp b
      _ ≤ 2*((Real.log N)^2/n) := by rw [hE]; gcongr
      _ ≤ 4*(Real.log N)^2/N := by
        rw [←mul_div_assoc,div_le_div_iff₀ hn' hN]
        have hne : N ≤ 2*(n:ℝ) := by
          unfold N
          linarith [show (1:ℝ)≤n by exact_mod_cast hn]
        nlinarith only [mul_le_mul_of_nonneg_left hne (sq_nonneg (Real.log N))]
      _ ≤ _ := div_le_div_of_nonneg_right hspan.1 hN.le
  change 1-gaussianEndpointSpan n/N ≤ Real.tanh b
  linarith only [hh]

private theorem eventually_gaussianEndpoint_projection_fraction {R : ℕ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      4*(gaussianEndpointSamples R n:ℝ)*gaussianEndpointSpan n/((n:ℝ)+1) ≤ 1/2 := by
  obtain ⟨C,hC,hC'⟩ := exists_eventually_gaussianEndpointBoxes_le_loglog
  have ht : Tendsto (fun n : ℕ => (Real.log ((n:ℝ)+1))^3/((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,one_mul,add_zero] using h
  have ht' : Tendsto (fun n : ℕ => (24*(R:ℝ)*C)*((Real.log ((n:ℝ)+1))^3/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (24*(R:ℝ)*C)
  have hlimit := ht'.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hlimit,hC',eventually_gaussianEndpointSpan_bounds,
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hlim hm hW hx
  let x := Real.log ((n:ℝ)+1)
  have hm₁ : (gaussianEndpointSamples R n:ℝ) ≤ (R:ℝ)*C*x := by
    rw [gaussianEndpointSamples,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
    exact hm.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]) hC.le)
  have hB : 4*(gaussianEndpointSamples R n:ℝ)*gaussianEndpointSpan n ≤ (24*(R:ℝ)*C)*x^3 := by
    calc
      _ ≤ 4*((R:ℝ)*C*x)*(6*x^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hm₁ (by norm_num)) hW.2
        (zero_le_one.trans (gaussianEndpointSpan_ge_one _)) (by positivity)
      _ = _ := by ring
  have hm' := div_le_div_of_nonneg_right hB (by positivity : 0≤(n:ℝ)+1)
  rw [←mul_div_assoc] at hlim
  exact hm'.trans hlim

theorem eventually_gaussianEndpointBlockSize_bounds {R : ℕ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      let m := gaussianEndpointSamples R n
      let h := gaussianEndpointBlockSize R n
      let W := gaussianEndpointSpan n
      0 < h ∧ m*h ≤ n+1 ∧ W/((n:ℝ)+1) ≤ 1 ∧
        (h:ℝ)*(W/((n:ℝ)+1)) ≤ 1/2 ∧
        ((n:ℝ)+1)/(8*(m:ℝ)*W) ≤ h ∧ gaussianEndpointLastBox n+1 ≤ n+1 := by
  filter_upwards [eventually_gaussianEndpoint_projection_fraction hR] with n hn
  dsimp only
  let N := (n:ℝ)+1
  let m := gaussianEndpointSamples R n
  let h := gaussianEndpointBlockSize R n
  let W := gaussianEndpointSpan n
  let H := N/(4*(m:ℝ)*W)
  have hN : 0<N := by unfold N; positivity
  have hm : 0 < m := gaussianEndpointSamples_pos hR
  have hm₁ : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hW : 1≤W := gaussianEndpointSpan_ge_one n
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hD : 0 < 4*(m:ℝ)*W := by positivity
  change 4*(m:ℝ)*W/N ≤ 1/2 at hn
  have h₁ : 2 ≤ H := by
    unfold H
    apply (le_div_iff₀ hD).mpr
    linarith only [(div_le_iff₀ hN).mp hn]
  have hlo : (h:ℝ) ≤ H := Nat.floor_le (by linarith only [h₁])
  have hhi : H < (h:ℝ)+1 := Nat.lt_floor_add_one H
  have hhalf : H/2 ≤ (h:ℝ) := by linarith only [hhi,h₁]
  have hh₀ : (0:ℝ) < h := by linarith only [hhalf,h₁]
  have hh : 0 < h := Nat.cast_pos.mp hh₀
  have hmul : (h:ℝ)*(4*(m:ℝ)*W) ≤ N := (le_div_iff₀ hD).mp hlo
  have hmN : (m:ℝ)*(h:ℝ) ≤ N := by
    have he : (m:ℝ)*(h:ℝ) ≤ (h:ℝ)*(4*(m:ℝ)*W) := by
      rw [mul_comm (m:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left hW hm₀.le,hm₀.le]
    exact he.trans hmul
  have hs : W/N ≤ 1 := (div_le_one hN).mpr (by
    have h' := mul_le_mul_of_nonneg_right hm₁ hW₀.le
    linarith only [h',hW₀,(div_le_iff₀ hN).mp hn])
  have hsh : (h:ℝ)*(W/N) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ hN]
    have he := mul_le_mul_of_nonneg_right hm₁ (mul_nonneg hh₀.le hW₀.le)
    have he' : (h:ℝ)*W*4 ≤ (h:ℝ)*(4*(m:ℝ)*W) := by
      simpa only [one_mul,show (m:ℝ)*((h:ℝ)*W)*4=(h:ℝ)*(4*(m:ℝ)*W) by ring] using
        mul_le_mul_of_nonneg_right he (show (0:ℝ)≤4 by norm_num)
    have hquarter := (le_div_iff₀ (show (0:ℝ)<4 by norm_num)).mpr (he'.trans hmul)
    exact hquarter.trans (by linarith only [hN])
  have hsize : N/(8*(m:ℝ)*W) ≤ h := by
    have he : N/(8*(m:ℝ)*W)=H/2 := by unfold H; rw [div_div]; congr 1; ring
    rwa [he]
  have hfit : m*h ≤ n+1 := by unfold N at hmN; exact_mod_cast hmN
  refine ⟨hh,hfit,hs,hsh,hsize,?_⟩
  have haux : m ≤ n+1 := (Nat.le_mul_of_pos_right _ hh).trans hfit
  exact (Nat.le_mul_of_pos_left _ hR).trans haux

end KacLimitSet2611
