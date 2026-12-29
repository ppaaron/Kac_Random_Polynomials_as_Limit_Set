import KacChapterSeven.ClockBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def earlyWeight (K i : ℕ) := padScale K^10 / Real.sqrt ((i:ℝ)+1)
def lateWeight (K M _i : ℕ) := padScale K^10 / ((M:ℝ)+1)

theorem earlyWeight_pos (K i : ℕ) : 0 < earlyWeight K i := by
  unfold earlyWeight padScale; positivity

theorem lateWeight_pos (K M i : ℕ) : 0 < lateWeight K M i := by
  unfold lateWeight padScale; positivity

theorem pad_small {t δ : ℝ} (ht : t < 0) (hd : 0 < δ) (l : ℕ) (C : ℝ) :
    ∀ᶠ K : ℕ in atTop, C*padScale K^l*(K:ℝ)^t ≤ δ := by
  filter_upwards [padScale_growth.eventually (eventually_ge_atTop (C/δ)),
    padScale_subpower (l+1) (neg_pos.mpr ht),eventually_gt_atTop 0] with K h hl hk
  have hA : 0 < padScale K := Real.exp_pos _
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h) (by positivity : 0 ≤ padScale K^l)
  rw [Real.rpow_neg (by positivity)] at hl
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (K:ℝ)^t)).trans
  rw [show padScale K*δ*padScale K^l = δ*padScale K^(l+1) by ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hd.le) (by positivity)).trans_eq
  field_simp

theorem early_alpha {K M : ℕ} (ha : 1 ≤ padScale K) :
    ∑ i ∈ Finset.range (M+1), earlyWeight K i ^ alpha ≤
      padScale K^10 * (3*((M:ℝ)+1)^(1-alpha/2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (power_sum_early M) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [earlyWeight,Real.div_rpow (by positivity) (by positivity),Real.sqrt_eq_rpow,
    ←Real.rpow_mul (by positivity),show 1/2*alpha=alpha/2 by ring,Real.rpow_neg (by positivity),
    ←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ ha)
    (by norm_num [alpha])) (by positivity)

theorem early_tail {r δ : ℝ} (hr : 0 < r) (hr' : r < fraction) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∀ w, ClockWeight K w →
      clocks.real {x | 1 ≤ clockBudget w (earlyWeight K) (powerCount r K + 1) x} ≤ δ := by
  have ht : -clockExponent+r*(1-alpha/2) < 0 := by
    unfold clockExponent alpha
    linarith
  filter_upwards [pad_small ht hd 10 12,padScale_growth.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with K h ha hk w hw
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hp : (powerCount r K:ℝ)+1 ≤ 2*(K:ℝ)^r := by
    linarith only [powerCount_le r K,Real.one_le_rpow hK hr.le]
  have he : ((powerCount r K:ℝ)+1)^(1-alpha/2) ≤ 2*(K:ℝ)^(r*(1-alpha/2)) := by
    apply (Real.rpow_le_rpow (by positivity) hp (by norm_num [alpha] : 0 ≤ 1-alpha/2)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (by norm_num) (by norm_num [alpha])) (by positivity)
  have hw' := hw.pos hk
  apply (budget_tail hw' (earlyWeight_pos _) _).trans
  apply le_trans _ h
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hw.2 (by norm_num)) (early_alpha ha)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (earlyWeight_pos K i).le _) (by positivity)).trans
  rw [Real.rpow_add (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ padScale K^10*(K:ℝ)^(-clockExponent)
    by positivity)]

end KacChapterSeven
