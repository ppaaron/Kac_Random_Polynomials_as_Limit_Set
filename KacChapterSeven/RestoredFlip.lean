import KacChapterSeven.MarkSign

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem mark_timeout {v : ℝ} (hv : v < 1) :
    ∀ᶠ K in atTop, ∀ n : ℕ, K ≤ n → ∀ p : ℝ, (K:ℝ)^(-v) ≤ p → p < 1 →
      10^11 ≤ (↑((n+1)/2:ℕ):ℝ)*p ∧
      Real.exp (-(rateSum p (n+1)*(p*padScale K))) ≤ 0.00000001 := by
  filter_upwards [nat_power_large (sub_pos.mpr hv) (2*10^11),
    padScale_growth.eventually (eventually_ge_atTop (2*10^9)),eventually_gt_atTop 0]
    with K h ha hk n hn p hp hp'
  have hK : (0:ℝ) < K := by positivity
  have hp₀ := lt_of_lt_of_le (by positivity) hp
  have hn₀ : (K:ℝ) ≤ 2*(↑((n+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show K ≤ 2*((n+1)/2) by omega)
  have hl : 2*10^11 ≤ (K:ℝ)*p := by
    rw [sub_eq_add_neg,Real.rpow_add hK,Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hp hK.le)
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hn₀ hp₀.le]
  have hv' : 10^10 ≤ (↑(n+1:ℕ):ℝ)*p := by
    have h₁ : (K:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast (show K ≤ n+1 by omega)
    linarith only [hl,mul_le_mul_of_nonneg_right h₁ hp₀.le]
  have h₂ : 1/2 ≤ p*rateSum p (n+1) := by
    rw [rate_identity]
    linarith only [geometric_small hp₀ hp' hv']
  rw [mul_left_comm,←mul_assoc,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul h₂ ha (by norm_num) (by linarith only [h₂])]

def markFlips (w m : ℝ) (Y : Path) (n : ℕ) (σ p : ℝ) :=
  {z | restoredEval w m Y n σ p z * restoredEval w m Y n σ (p/gridStretch) z < 0}

theorem markFlips_meas (w m : ℝ) (Y : Path) (n : ℕ) (σ p : ℝ) :
    MeasurableSet (markFlips w m Y n σ p) :=
  measurableSet_lt ((restoredEval_meas _ _ _ _ _ _).mul (restoredEval_meas _ _ _ _ _ _))
    measurable_const

theorem restored_flip {u v : ℝ} (hu : fraction < u) (hv : v < 1) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, K ≤ n → n < 2*K → ∀ m a b X g,
      Ambient K n m a b X → gaussianMatch K n X g → signedRootPrefix n g →
      ∀ σ : ℝ, |σ|=1 → ∀ p : ℝ, (K:ℝ)^(-v) ≤ p/gridStretch → p ≤ (K:ℝ)^(-u) →
      0.00049965 ≤ restorations.real (markFlips w m (rawBackground a b X) n σ p) := by
  have hu' : 0 < u := by unfold fraction at hu; linarith
  filter_upwards [mark_sign hu,mark_timeout hv,clockWeight_hits,eventually_gt_atTop 0,
    nat_power_small (neg_neg_of_pos hu') (by norm_num : (0:ℝ)<0.0001)]
    with K h ht hc hk hl w hw n hn hn' m a b X g hX hm hg σ hσ p hp hp'
  have hq : 0 < p/gridStretch := lt_of_lt_of_le (by positivity) hp
  have hs := zero_lt_one.trans stretch_gt
  have hp₀ : 0 < p := by simpa using (lt_div_iff₀ hs).mp hq
  have hqp : p/gridStretch ≤ p := div_le_self hp₀.le stretch_gt.le
  have hp₁ : p < 1 := (hp'.trans hl).trans_lt (by norm_num)
  have ha : 0 < padScale K := Real.exp_pos _
  have ht₁ := ht n hn p (hp.trans hqp) hp₁
  have ht₂ := ht n hn _ hp (hqp.trans_lt hp₁)
  have hh := h w hw n hn' m a b X g hX hm hg σ hσ
  exact flip_probability hp₀ (hp'.trans hl) hσ (by omega) ht₁.1
    (restoredEval_meas _ _ _ _ _ _) (restoredEval_meas _ _ _ _ _ _)
    (measurableSet_le measurable_const (hitMass_meas _ _)) (hc w hw n hn')
    (mul_nonneg hp₀.le ha.le) (mul_nonneg hq.le ha.le) ht₁.2 ht₂.2
    (hh _ hp₀ hp') (hh _ hq (hqp.trans hp'))

end KacChapterSeven
