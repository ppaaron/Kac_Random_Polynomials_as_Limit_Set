import KacChapterSeven.ShortGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem short_decay (C : ℕ) : ∀ᶠ K : ℕ in atTop, ∀ n ≥ K, ∀ t ≥ shortStart n,
    padScale K ^ C * Real.exp (-t) ≤ padE K := by
  filter_upwards [main_start_dominates (by norm_num : (0.8:ℝ) < 0.95) ((C:ℝ)+4),
    eventually_gt_atTop 0] with K hK hk n hn t ht
  have hl : shortStart K ≤ shortStart n :=
    Real.rpow_le_rpow (Real.log_natCast_nonneg _)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hn)) (by norm_num)
  unfold padE padScale
  rw [← Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_neg,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hu : kacMainWindowStart 0.95 K ≤ t := hl.trans ht
  linarith only [hu,hK]

theorem short_allowance :
    ∀ᶠ K in atTop, ∀ n : ℕ, K ≤ n → n < 2*K → ∀ t ≥ shortStart n,
      padE K + (14*padU K*Real.exp (-t)+280*(3*padE K)) + padE K ≤ shortError n/2 := by
  filter_upwards [short_decay (5*basePower 1),padScale_growth.eventually
    (eventually_ge_atTop 100),eventually_ge_atTop 2] with K hdec hA hK n hn hn' t ht
  have hp : 0 < padScale K := Real.exp_pos _
  have he : 870*padE K ≤ shortError n/2 := by
    have h₁ : Real.exp (kacMainWindowStart 0.8 n) ≤ padScale K ^ 2 := by
      unfold padScale
      rw [← Real.exp_nat_mul,Nat.cast_ofNat]
      exact Real.exp_le_exp.mpr (main_start_upper hK hn'.le)
    have h₂ : (padScale K^2)⁻¹ ≤ shortError n := by
      have hh := inv_anti₀ (Real.exp_pos _) h₁
      unfold shortError kacMainTolerance
      rw [Real.exp_neg]
      linarith only [hh]
    apply le_trans _ (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2))
    unfold padE
    field_simp
    nlinarith only [hA]
  have hd := hdec n hn t ht
  unfold padU
  linarith only [hd,he]

theorem short_cut_size {r : ℝ} (hr : 1/2 < r) (hr' : r < 1) :
    ∀ᶠ K in atTop, powerCount r K ≤ K ∧ padScale K^4 ≤ (powerCount r K:ℝ)+1 ∧
      ∀ n : ℕ, K ≤ n → n < 2*K →
        100*logHorizon n * Real.sqrt n ≤ (powerCount r K:ℝ)+1 := by
  filter_upwards [eventually_ge_atTop 2,log_le_pad,padScale_subpower 5 (sub_pos.mpr hr),
    padScale_growth.eventually (eventually_ge_atTop 200)] with K hK hl hp ha
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₁ : powerCount r K ≤ K := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (powerCount_le _ _).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hk hr'.le
  have hs : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hk
  have h₂ : padScale K ^ 5 * Real.sqrt K ≤ (powerCount r K:ℝ)+1 := by
    apply (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)).trans
    rw [Real.sqrt_eq_rpow,←Real.rpow_add (by positivity),sub_add_cancel]
    exact (Nat.lt_floor_add_one _).le
  have h₃ : 200*padScale K ^ 4 * Real.sqrt K ≤ (powerCount r K:ℝ)+1 := by
    apply le_trans _ h₂
    rw [pow_succ (padScale K) 4,mul_comm 200]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
  refine ⟨h₁,?_,?_⟩
  · apply le_trans _ h₃
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 200*padScale K^4)
    linarith only [hh,show 0 ≤ padScale K^4 by positivity]
  · intro n hn hu
    have hlog : logHorizon n ≤ padScale K^4 :=
      (Real.log_le_log (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hu.le) _)).trans hl
    have hv : Real.sqrt n ≤ 2*Real.sqrt K := by
      rw [Real.sqrt_le_iff]
      have hn' : (n:ℝ) < 2*K := by exact_mod_cast hu
      exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt (by positivity)]; linarith only [hn',hk]⟩
    apply le_trans _ h₃
    rw [show 200*padScale K^4 * Real.sqrt K = 100*padScale K^4 * (2*Real.sqrt K) by ring]
    have := horizon_pos n
    gcongr

end KacChapterSeven
