import KacChapterSeven.MarkScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem large_amplitude {u : ℝ} (hu : fraction < u) (e : ℕ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ p : ℝ, 0 < p → p ≤ (K:ℝ)^(-u) →
      p*padScale K ≤ w ∧ padScale K^e < Real.sqrt p*(signReserve*markAmplitude w (p*padScale K)) := by
  let q := u*((3999:ℝ)+1/2)-clockExponent*((3999:ℝ)+1)
  have hq : 0 < q := by
    unfold q clockExponent
    linarith only [hu]
  filter_upwards [padScale_subpower (e+2*(3999+1)+1) hq,
    padScale_subpower 2 (sub_pos.mpr (clockExponent_bounds.2.trans hu)),
    padScale_growth.eventually (eventually_ge_atTop 2000000),
    eventually_gt_atTop 0] with K h h' ha hk w hw p hp hp'
  have hK : (0:ℝ)<K := by positivity
  have hA : 0 < padScale K := Real.exp_pos _
  have hw' : (K:ℝ)^(-clockExponent) ≤ w*padScale K :=
    le_trans (by linarith only [hw.1] : (K:ℝ)^(-clockExponent) ≤ w*2)
      (mul_le_mul_of_nonneg_left (by linarith only [ha]) (hw.pos hk).le)
  constructor
  · apply le_of_mul_le_mul_right _ hA
    rw [mul_assoc,←sq]
    apply le_trans _ hw'
    apply (mul_le_mul hp' h' (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_add hK,show -u+(u-clockExponent) = -clockExponent by ring]
  · have hh : (K:ℝ)^q ≤ Real.sqrt p*markAmplitude w (p*padScale K)*padScale K^(2*(3999+1)) := by
      simpa only [q,Nat.cast_ofNat,markAmplitude] using mark_power_lower hK hA hw' hp hp' 3999
    have hc : 1 < signReserve*padScale K := by unfold signReserve; linarith only [ha]
    have hs : 0 ≤ signReserve := by norm_num [signReserve]
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hA.le (2*(3999+1)))
    rw [←pow_add]
    refine (lt_mul_of_one_lt_right (by positivity) hc).trans_le ?_
    rw [mul_left_comm,←pow_succ]
    apply (mul_le_mul_of_nonneg_left (h.trans hh) hs).trans_eq
    rw [←mul_assoc,mul_left_comm signReserve]

theorem sqrt_offset {K n : ℕ} (hk : 0 < K) (hn : n < 2*K) {u p b m : ℝ}
    (hu : fraction < u) (hp' : p ≤ (K:ℝ)^(-u))
    (hb : |b-m| ≤ (K:ℝ)^(-(3/4):ℝ)) {H : ℝ} (hH : 1 ≤ H) :
    Real.sqrt p*(((n:ℝ)+1)*|b-m| +(H+1)*(K:ℝ)^(1/4:ℝ)) ≤ 4*H := by
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₁ : (n:ℝ)+1 ≤ 2*K := by exact_mod_cast (show n+1 ≤ 2*K by omega)
  have h₂ : ((n:ℝ)+1)*|b-m| ≤ 2*(K:ℝ)^(1/4:ℝ) := by
    apply (mul_le_mul h₁ hb (abs_nonneg _) (by positivity)).trans_eq
    rw [mul_assoc,show (1:ℝ)/4 = 1+(-(3/4):ℝ) by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  have h₃ : Real.sqrt p*(K:ℝ)^(1/4:ℝ) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp') (by positivity)).trans
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),←Real.rpow_add (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hK (by unfold fraction at hu; linarith only [hu])
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ H+1 by linarith)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg p)
  linarith only [h₃,h₄,h₅,hH]

end KacChapterSeven
