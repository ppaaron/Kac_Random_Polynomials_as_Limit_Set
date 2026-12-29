import KacChapterSeven.SelectedDegree

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def padScale (K : ℕ) := Real.exp (kacMainWindowStart 0.8 K)

theorem padScale_growth : Tendsto padScale atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_kacMainWindowStart_atTop (by norm_num : (0:ℝ)<0.8))

theorem padScale_subpower (l : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ K : ℕ in atTop, padScale K ^ l ≤ (K:ℝ)^q := by
  have hu := (tendsto_kacMainWindowStart_div_log
    (by norm_num : (0.8:ℝ)<1)).const_mul (l:ℝ)
  rw [mul_zero] at hu
  filter_upwards [hu.eventually (ge_mem_nhds hq),eventually_gt_atTop 1] with K h hk
  have hp : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  rw [←mul_div_assoc,div_le_iff₀ hp] at h
  unfold padScale
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by positivity),mul_comm (Real.log _)]
  exact Real.exp_le_exp.mpr h

theorem main_start_dominates {a b : ℝ} (hb : a < b) (C : ℝ) :
    ∀ᶠ K : ℕ in atTop, C * kacMainWindowStart a K ≤ kacMainWindowStart b K := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_log_natCast_atTop).eventually
    (eventually_ge_atTop C),eventually_gt_atTop 1] with K h hk
  have hp : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  unfold kacMainWindowStart
  have h' : C ≤ Real.log K ^ (b-a) := h
  rw [Real.rpow_sub hp] at h'
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hp a)).mp h'

theorem main_start_upper {K n : ℕ} (hK : 2 ≤ K) (hn : n ≤ 2*K) :
    kacMainWindowStart 0.8 n ≤ 2*kacMainWindowStart 0.8 K := by
  have h' : (n:ℝ) ≤ (K:ℝ)^2 := by
    exact_mod_cast (show n ≤ K^2 by nlinarith)
  have hu : Real.log n ≤ 2*Real.log K := by
    have hl := Real.log_natCast_nonneg K
    by_cases h : n = 0
    · simp only [h,Nat.cast_zero,Real.log_zero]; positivity
    have hlog := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at hlog
    simpa using hlog
  unfold kacMainWindowStart
  apply (Real.rpow_le_rpow (Real.log_natCast_nonneg n) hu (show (0:ℝ) ≤ 0.8 by norm_num)).trans
  rw [Real.mul_rpow (by norm_num) (Real.log_natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (0.8:ℝ) ≤ 1)) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)

end KacChapterSeven
