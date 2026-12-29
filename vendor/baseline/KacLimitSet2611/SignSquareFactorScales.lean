import Mathlib

/-! Logarithmic factor cutoff and the growing odd modulus used for
smaller factors. The residue mixing error is summable. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def signSquareFactorCutoff (N : ℕ) : ℕ :=
  ⌈16*Real.log (N:ℝ)⌉₊

noncomputable def signSquareFactorModulus (N : ℕ) : ℕ :=
  2*⌊(N:ℝ)^(2/5:ℝ)⌋₊+1

theorem signSquareFactorModulus_odd (N : ℕ) : Odd (signSquareFactorModulus N) :=
  ⟨_,rfl⟩

theorem eventually_signSquareFactor_scales :
    ∀ᶠ N : ℕ in atTop,
      let r := (N:ℝ)^(1/20:ℝ)
      let q := signSquareFactorModulus N
      1728 ≤ r ∧ (signSquareFactorCutoff N:ℝ) ≤ r ∧
        Real.log (N:ℝ) ≤ r ∧ r^8 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 3*r^8 := by
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^(1/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/20 by norm_num)).bound
    (show (0:ℝ)<1/32 by norm_num)
  filter_upwards [hpow.eventually (eventually_ge_atTop (1728:ℝ)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog,eventually_ge_atTop (1:ℕ)]
    with N hR hlogN hN
  dsimp only
  let r := (N:ℝ)^(1/20:ℝ)
  have hN₁ : (1:ℝ)≤ N := by exact_mod_cast hN
  have hlog₀ := Real.log_nonneg hN₁
  change ‖Real.log (N:ℝ)‖≤(1/32:ℝ)*‖r‖ at hlogN
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hlog₀,abs_of_nonneg (by positivity : 0≤ r)] at hlogN
  have hD : (signSquareFactorCutoff N:ℝ)≤ r := by
    have ht := Nat.ceil_lt_add_one (show 0≤16*Real.log (N:ℝ) by positivity)
    change (signSquareFactorCutoff N:ℝ)<_ at ht
    linarith only [ht,hlogN,hR]
  have hr : r^8=(N:ℝ)^(2/5:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hq := Nat.lt_floor_add_one ((N:ℝ)^(2/5:ℝ))
  have hq' := Nat.floor_le (show 0≤(N:ℝ)^(2/5:ℝ) by positivity)
  have hBase : 1≤(N:ℝ)^(2/5:ℝ) := Real.one_le_rpow hN₁ (by norm_num)
  have hLower : r^8≤(signSquareFactorModulus N:ℝ) := by
    rw [hr,signSquareFactorModulus]
    push_cast
    linarith only [hq,hBase]
  have hUpper : (signSquareFactorModulus N:ℝ)≤3*r^8 := by
    rw [hr,signSquareFactorModulus]
    push_cast
    linarith only [hq',hBase]
  exact ⟨hR,hD,by linarith only [hlogN,hR],hLower,hUpper⟩

theorem eventually_signSquareFactor_modular_error :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0<d → d≤ signSquareFactorCutoff N →
      let q := signSquareFactorModulus N
      (q:ℝ)^(d-1)*Real.exp (-((N/(2*d):ℕ):ℝ)/(8*(q:ℝ)^2)) ≤ (N:ℝ)⁻¹^3 := by
  filter_upwards [eventually_signSquareFactor_scales,eventually_ge_atTop (1:ℕ)]
    with N hS hN d hd hdN
  let r := (N:ℝ)^(1/20:ℝ)
  let q := signSquareFactorModulus N
  let b : ℕ := N/(2*d)
  obtain ⟨hr,hcut,hlog,hqlo,hqhi⟩ := hS
  change 1728≤ r at hr
  change Real.log (N:ℝ)≤ r at hlog
  change (q:ℝ)≤3*r^8 at hqhi
  have hr₀ : 0<r := by linarith only [hr]
  have hr₁ : 1≤ r := by linarith only [hr]
  have hn₁ : (1:ℝ)≤ N := by exact_mod_cast hN
  have hn₀ : (0:ℝ)<N := zero_lt_one.trans_le hn₁
  have hqr : (0:ℝ)<q := Nat.cast_pos.mpr (signSquareFactorModulus_odd N).pos
  have hdR : (d:ℝ)≤ r := (Nat.cast_le.mpr hdN).trans hcut
  have hPow : r^20=(N:ℝ) := by
    unfold r
    rw [←Real.rpow_natCast,←Real.rpow_mul hn₀.le]
    norm_num
  have hlogq : Real.log (q:ℝ)≤ Real.log (N:ℝ) := by
    apply Real.log_le_log hqr
    apply hqhi.trans
    have hpow : 3≤ r^12 := (show 3≤ r by linarith only [hr]).trans
      (by simpa only [pow_one] using (pow_le_pow_right₀ hr₁ (by norm_num : (1:ℕ)≤12)))
    calc
      3*r^8 ≤ r^12*r^8 := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by rw [←pow_add,hPow]
  have hb₁ : (N:ℝ)<2*(d:ℝ)*((b:ℝ)+1) := by
    have hmod := Nat.mod_lt N (show 0<2*d by positivity)
    have h := Nat.mod_add_div N (2*d)
    have he : N<2*d*(b+1) := by
      unfold b
      rw [Nat.mul_add,Nat.mul_one]
      omega
    exact_mod_cast he
  have hb₂ : (N:ℝ)<2*r*((b:ℝ)+1) := hb₁.trans_le (by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by norm_num : (0:ℝ)≤2))
      (show (0:ℝ)≤(b:ℝ)+1 by positivity)
    exact h)
  have hn4 : 4*r≤(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      ((show 4≤ r by linarith only [hr]).trans
        (by simpa only [pow_one] using (pow_le_pow_right₀ hr₁ (by norm_num : (1:ℕ)≤19))))
      hr₀.le
    rw [show r^19*r=r^20 by exact (pow_succ r 19).symm,hPow] at h
    exact h
  have hb₃ : r^19/4≤(b:ℝ) := by
    apply (mul_le_mul_iff_right₀ hr₀).mp
    have h := show r*(r^19/4)=(N:ℝ)/4 by rw [←hPow]; ring
    rw [h]
    nlinarith only [hb₂,hn4]
  have hqSq : (q:ℝ)^2≤9*r^16 := by
    have h := pow_le_pow_left₀ hqr.le hqhi 2
    exact h.trans_eq (by ring)
  have hE : r^3/288 ≤ (b:ℝ)/(8*(q:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity : 0<8*(q:ℝ)^2)).mpr
    calc
      _ ≤ (r^3/288)*(8*(9*r^16)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqSq (by norm_num)) (by positivity)
      _ = r^19/4 := by ring
      _ ≤ _ := hb₃
  have hDLog : ((d-1:ℕ):ℝ)*Real.log (q:ℝ)≤ r^2 := by
    rw [pow_two]
    have hQ : (1:ℝ)≤ q := by
      exact_mod_cast (Nat.succ_le_of_lt (signSquareFactorModulus_odd N).pos : 1≤ signSquareFactorModulus N)
    exact mul_le_mul ((Nat.cast_le.mpr (Nat.sub_le d 1)).trans hdR) (hlogq.trans hlog)
      (Real.log_nonneg hQ) hr₀.le
  have hDom : r^2+3*r≤ r^3/288 := by
    have ha := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
    have hb := mul_le_mul_of_nonneg_right hr₁ hr₀.le
    nlinarith only [ha,hb]
  have hExp : ((d-1:ℕ):ℝ)*Real.log (q:ℝ)-(b:ℝ)/(8*(q:ℝ)^2)≤-3*Real.log (N:ℝ) := by
    linarith only [hDLog,hE,hDom,hlog]
  change (q:ℝ)^(d-1)*Real.exp (-(b:ℝ)/(8*(q:ℝ)^2)) ≤ _
  calc
    _ = Real.exp (((d-1:ℕ):ℝ)*Real.log (q:ℝ)-(b:ℝ)/(8*(q:ℝ)^2)) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log hqr,neg_div]
    _ ≤ Real.exp (-3*Real.log (N:ℝ)) := Real.exp_le_exp.mpr hExp
    _ = _ := by
      rw [neg_mul,Real.exp_neg,show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hn₀,inv_pow]

end KacLimitSet2611
