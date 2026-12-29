import KacChapterSeven.ClockCap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def clockBudget (w : ℝ) (c : Path) (N : ℕ) (x : Path) :=
  ∑ i ∈ Finset.range N, clockCap (w*(c i)^alpha) (x i)

theorem budget_meas (w : ℝ) (c : Path) (N : ℕ) : Measurable (clockBudget w c N) :=
  Finset.measurable_fun_sum _ (fun i _ => (clockCap_meas _).comp (measurable_pi_apply i))

theorem budget_tail {w : ℝ} (hw : 0 < w) {c : Path} (hc : ∀ i, 0 < c i) (N : ℕ) :
    clocks.real {x | 1 ≤ clockBudget w c N x} ≤ 2*w*∑ i ∈ Finset.range N, (c i)^alpha := by
  let f (i : ℕ) (x : Path) := clockCap (w*(c i)^alpha) (x i)
  have hz (i : ℕ) := mul_pos hw (Real.rpow_pos_of_pos (hc i) alpha)
  have hi (i : ℕ) : Integrable (f i) clocks :=
    (clock_law i).integrable_comp_of_integrable (cap_integral (hz i)).1
  have h (i : ℕ) : (∫ x, f i x ∂clocks) ≤ 2*w*(c i)^alpha := by
    have he := integral_map (μ:=clocks) (clock_law i).measurable.aemeasurable
      (clockCap_meas (w*(c i)^alpha)).aestronglyMeasurable
    rw [(clock_law i).map_eq] at he
    rw [mul_assoc]
    exact he.symm.trans_le (cap_integral (hz i)).2
  have hn : ∀ x, 0 ≤ clockBudget w c N x :=
    fun _ => Finset.sum_nonneg (fun i _ => (clockCap_bounds (hz i)).1)
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all clocks hn)
    (integrable_finset_sum _ (fun i _ => hi i)) 1
  rw [one_mul] at ht
  apply ht.trans
  unfold clockBudget
  rw [Finset.mul_sum,integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => h i

theorem budget_under {w : ℝ} (hw : 0 < w) {c : Path} (hc : ∀ i, 0 < c i)
    {N : ℕ} {x : Path} (h : clockBudget w c N x < 1) :
    (∑ i ∈ Finset.range N, c i*markAmplitude w (x i)) < 1 ∧
      ∀ i < N, c i*markAmplitude w (x i) < 1 := by
  have hh (i : ℕ) (hi : i ∈ Finset.range N) : clockCap (w*(c i)^alpha) (x i) < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum (f:=fun j => clockCap (w*(c j)^alpha) (x j))
      (fun j _ => (clockCap_bounds (mul_pos hw (Real.rpow_pos_of_pos (hc j) _))).1) hi) h
  constructor
  · exact lt_of_eq_of_lt (Finset.sum_congr rfl fun i hi => clockCap_uncap (hc i) (hh i hi)) h
  · intro i hi
    have hl := hh _ (Finset.mem_range.mpr hi)
    exact lt_of_eq_of_lt (clockCap_uncap (hc i) hl) hl

theorem power_sum_early (M : ℕ) :
    ∑ i ∈ Finset.range (M+1), ((i:ℝ)+1)^(-(alpha/2)) ≤ 3*((M:ℝ)+1)^(1-alpha/2) := by
  have h := sum_power_lags_le (K:=M+1) (by omega) (by norm_num [alpha] : 0 ≤ alpha/2)
    (by norm_num [alpha])
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel] at h
  simp only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [alpha]) (by positivity))

end KacChapterSeven
