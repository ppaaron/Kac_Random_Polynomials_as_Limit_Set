import KacLimitSet2611.KacOriginBandGrowth
import KacLimitSet2611.KacOriginPrefixCutoff

/-! Every tested coefficient window fits inside the original polynomial
when its band index is sublogarithmic and its height is logarithmic. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def originDegreeHeightTarget (δ : ℝ) (n : ℕ) : ℕ :=
  ⌈δ*Real.log ((n:ℝ)+3)⌉₊

noncomputable def originDegreeHeightFloor (K H : ℝ) (n : ℕ) : ℕ :=
  ⌈H+K*Real.log (Real.log ((n:ℝ)+3))⌉₊

theorem eventually_origin_degree_support_fits {β g δ : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hg : 1 < g) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let R := originLastBand g (kacMainWindowStart β n)
      let T := originDegreeHeightTarget δ n
      R ≤ n ∧ T ≤ n ∧ ∀ r ≤ R, ∀ h ≤ T, originBandUpperIndex g r (h:ℝ)≤n+1 := by
  let C₁ := 2*(2/Real.log g+1)
  let C₂ := δ+1
  let C := 16*g*(C₁+C₂+1)
  have hlog : 0 < Real.log g := Real.log_pos hg
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  have hC : 0 < C := by unfold C; positivity
  have hCc : C₁+C₂+1≤C := by
    unfold C
    have hh : 1≤16*g := by linarith only [hg]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (by positivity : 0≤C₁+C₂+1)
  have hlim : Tendsto (fun x : ℝ => C*x*Real.exp (-x/4)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/4) (by norm_num)
    have he (x : ℝ) : C*(x^(1:ℝ)*Real.exp (-(1/4:ℝ)*x)) =
        C*x*Real.exp (-x/4) := by
      rw [Real.rpow_one,show -(1/4:ℝ)*x= -x/4 by ring]
      ring
    simpa only [he,mul_zero] using h.const_mul C
  have he := tendsto_log_shifted_three_atTop.eventually
    (hlim.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)))
  filter_upwards [he,(tendsto_kacMainWindowStart_div_log hβ₁).eventually
    (eventually_le_nhds (show (0:ℝ)<1/8 by norm_num)),
    eventually_originLastBand_le_pow_log_shift hβ hg,
    tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (3:ℕ)] with n hE hA hR hL hn
  let N := (n:ℝ)+3
  let L := Real.log N
  let A := kacMainWindowStart β n
  let R := originLastBand g A
  let T := originDegreeHeightTarget δ n
  have hN : 0 < N := by unfold N; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hA₀ : 0 ≤ A := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₃ : (3:ℝ)≤n := by exact_mod_cast hn
  have hnlog : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hnlog' : Real.log (n:ℝ) ≤ L := Real.log_le_log hn₀ (by unfold N; linarith)
  have hAL : 2*A≤L/4 := by
    have h := (div_le_iff₀ hnlog).mp hA
    linarith only [h,hnlog']
  have hR₁ : (R:ℝ)≤C₁*L := by
    refine hR.trans ?_
    have hx : L^β≤L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hβ₁.le
    have hh : L^β+1≤2*L := by linarith only [hx,hL]
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2/Real.log g+1 by positivity)
    exact hh'.trans_eq (by unfold C₁; ring)
  have hT₁ : (T:ℝ)≤C₂*L := by
    refine (Nat.ceil_lt_add_one (mul_nonneg hδ.le hL₀.le)).le.trans ?_
    dsimp [C₂]
    nlinarith only [hL]
  have hCexp : C*L≤Real.exp (L/4) := by
    change C*L*Real.exp (-L/4)≤1 at hE
    rw [neg_div,Real.exp_neg,←div_eq_mul_inv] at hE
    have h := (div_le_iff₀ (Real.exp_pos (L/4))).mp hE
    simpa only [one_mul] using h
  have h17 : (C₁+C₂+1)*L≤Real.exp (L/4) :=
    (mul_le_mul_of_nonneg_right hCc hL₀.le).trans hCexp
  have hExpN : Real.exp (L/2)≤(n:ℝ) := by
    apply (sq_le_sq₀ (Real.exp_pos _).le hn₀.le).mp
    rw [pow_two,←Real.exp_add,show L/2+L/2=L by ring,Real.exp_log hN]
    dsimp [N]
    nlinarith only [hn₃,mul_nonneg hn₀.le (sub_nonneg.mpr hn₃)]
  have hExpN' : Real.exp (L/4)≤(n:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [hL₀])).trans hExpN
  have hRₙ : R ≤ n := Nat.cast_le.mp (hR₁.trans ((mul_le_mul_of_nonneg_right
    (by linarith only [hC₂] : C₁≤C₁+C₂+1) hL₀.le).trans (h17.trans hExpN')))
  have hTₙ : T ≤ n := Nat.cast_le.mp (hT₁.trans ((mul_le_mul_of_nonneg_right
    (by linarith only [hC₁] : C₂≤C₁+C₂+1) hL₀.le).trans (h17.trans hExpN')))
  refine ⟨hRₙ,hTₙ,?_⟩
  intro r hr h hh
  have hRexp : g^r≤g*Real.exp (2*A) := by
    have hR' : (R:ℝ)≤2*A/Real.log g+1 :=
      (Nat.ceil_lt_add_one (by positivity : 0≤2*A/Real.log g)).le
    have hr' : (r:ℝ)≤2*A/Real.log g+1 := (Nat.cast_le.mpr hr).trans hR'
    have hrlog := mul_le_mul_of_nonneg_right hr' hlog.le
    rw [add_mul,div_mul_cancel₀ _ hlog.ne',one_mul] at hrlog
    rw [←Real.exp_log (zero_lt_one.trans hg),←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hrlog]
  have hArg : (h:ℝ)+(r:ℝ)+1≤(C₁+C₂+1)*L := by
    have hr' := (Nat.cast_le (α:=ℝ)).mpr hr |>.trans hR₁
    have hh' := (Nat.cast_le (α:=ℝ)).mpr hh |>.trans hT₁
    nlinarith only [hr',hh',hL]
  apply Nat.ceil_le.mpr
  change (16:ℝ)*g^r*((h:ℝ)+(r:ℝ)+1)≤((n+1:ℕ):ℝ)
  calc
    _ ≤ 16*(g*Real.exp (2*A))*((C₁+C₂+1)*L) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRexp (by norm_num)) hArg (by positivity) (by positivity)
    _ = Real.exp (2*A)*(C*L) := by unfold C; ring
    _ ≤ Real.exp (L/4)*Real.exp (L/4) :=
      mul_le_mul (Real.exp_le_exp.mpr hAL) hCexp (by positivity) (by positivity)
    _ = Real.exp (L/2) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := hExpN.trans (by exact_mod_cast (Nat.le_succ n))

end KacLimitSet2611

