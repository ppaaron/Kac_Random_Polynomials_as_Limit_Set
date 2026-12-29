import KacChapterSeven.EarlyBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem late_tail {r δ : ℝ} (hr : 0.99 < r) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, n < 2*K →
      clocks.real {x | 1 ≤ clockBudget w (lateWeight K (powerCount r K)) (n+1) x} ≤ δ := by
  have ht : -clockExponent+(1-r*alpha) < 0 := by
    unfold clockExponent alpha fraction
    linarith
  filter_upwards [pad_small ht hd 10 4,padScale_growth.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with K h ha hk w hw n hn
  have hp : (n:ℝ)+1 ≤ 2*K := by exact_mod_cast (show n+1 ≤ 2*K by omega)
  have hw' := hw.pos hk
  apply (budget_tail hw' (lateWeight_pos _ _) _).trans
  unfold lateWeight
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have he : (padScale K^10 / ((powerCount r K:ℝ)+1))^alpha ≤ padScale K^10 / (K:ℝ)^(r*alpha) := by
    rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_mul (by positivity)]
    exact div_le_div₀ (by positivity) (Real.rpow_le_self_of_one_le (one_le_pow₀ ha)
      (by norm_num [alpha])) (by positivity) (Real.rpow_le_rpow (by positivity)
        (Nat.lt_floor_add_one _).le (by norm_num [alpha]))
  apply le_trans _ h
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hw.2 (by norm_num))
    (mul_le_mul hp he (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq
  rw [Real.rpow_add (by positivity),Real.rpow_sub (by positivity),Real.rpow_one]
  ring

def budgetFailure (K n M : ℕ) (w : ℝ) :=
  {x | 1 ≤ clockBudget w (earlyWeight K) (M+1) x} ∪
  {x | 1 ≤ clockBudget w (lateWeight K M) (n+1) x}

theorem budgetFailure_meas (K n M : ℕ) (w : ℝ) : MeasurableSet (budgetFailure K n M w) :=
  (measurableSet_le measurable_const (budget_meas _ _ _)).union
    (measurableSet_le measurable_const (budget_meas _ _ _))

theorem budget_failure_small {r δ : ℝ} (hr : 0.99 < r) (hr' : r < fraction) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w → ∀ n : ℕ, n < 2*K →
      clocks.real (budgetFailure K n (powerCount r K) w) ≤ δ := by
  have hd' : 0 < δ/2 := by positivity
  filter_upwards [early_tail (by linarith : 0 < r) hr' hd',late_tail hr hd']
    with K he hl w hw n hn
  exact (measureReal_union_le _ _).trans ((add_le_add (he w hw) (hl w hw n hn)).trans_eq
    (add_halves δ))

end KacChapterSeven
