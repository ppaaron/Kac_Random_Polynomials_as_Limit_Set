import KacChapterSeven.OutwardVariance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def offsetUnit (k : ℕ) (x : ℝ) := truncOffset k x / offsetSD k
def offsetLaw (k : ℕ) := outwardLaw.map (offsetUnit k)
def offsetPath (k : ℕ) (u : Path) : Path := fun i => offsetUnit k (u i)
def offsetBias (k : ℕ) := truncMean k - shift

theorem offsetUnit_meas (k : ℕ) : Measurable (offsetUnit k) :=
  (truncOffset_props k).1.div_const _

instance offsetLaw_prob (k : ℕ) : IsProbabilityMeasure (offsetLaw k) := by
  letI := outward_heavy.1
  exact Measure.isProbabilityMeasure_map (offsetUnit_meas _).aemeasurable

theorem offset_preserving (k : ℕ) :
    MeasurePreserving (offsetPath k) outP (iidCoefficientMeasure (offsetLaw k)) := by
  letI := outward_heavy.1
  exact ⟨measurable_pi_lambda _ (fun i => (offsetUnit_meas _).comp (measurable_pi_apply i)),
    Measure.infinitePi_map_pi (fun _ : ℕ => outwardLaw) (f := fun _ => offsetUnit k)
      (fun _ => offsetUnit_meas _)⟩

theorem offset_in_window {n k : ℕ} (hn : height k ≤ n) :
    scale k ≤ logHorizon n := by
  rw [logHorizon,Real.le_log_iff_exp_le (by positivity)]
  exact hn.trans (le_add_of_nonneg_right (by norm_num))

theorem offset_bounded :
    ∀ᶠ k in atTop, ∀ n : ℕ, height k ≤ n → BoundedUnit (logHorizon n) (offsetLaw k) := by
  filter_upwards [offsetSD_large,scale_tendsto.eventually (eventually_ge_atTop 2)] with k hk hb
  intro n hn
  have hp : 0 < offsetSD k := zero_lt_one.trans_le hk
  have hm := offsetUnit_meas k
  unfold offsetLaw
  refine ⟨?_,?_,?_⟩
  · apply (ae_map_iff hm.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
    filter_upwards with x
    rw [id_eq,offsetUnit,abs_div,abs_of_pos hp]
    have ht := offset_in_window hn
    exact (div_le_self (abs_nonneg _) hk).trans
      (((truncOffset_props k).2.1 x).trans (by nlinarith))
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [offsetUnit,integral_div,(truncOffset_props k).2.2,zero_div]
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    have he : (offsetSD k)^2 = ∫ x, truncOffset k x ^ 2 ∂outwardLaw :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    simp_rw [offsetUnit,div_pow,integral_div,← he,div_self (by positivity : (offsetSD k)^2 ≠ 0)]

theorem safe_offset_eq {k n : ℕ} {u : Path} (hk : 1 ≤ offsetSD k)
    (h : u ∈ safeBefore k n) {j : ℕ} (hj : j < n) :
    u j = offsetSD k * offsetPath k u j + offsetBias k := by
  rw [offsetPath,offsetUnit,mul_div_cancel₀ _ (by linarith : offsetSD k ≠ 0),
    truncOffset,trim,if_pos (h j hj),offsetBias]
  ring

theorem offset_bias_small : ∀ᶠ k in atTop, |offsetBias k| ≤ 1 := by
  have ht : Tendsto offsetBias atTop (𝓝 0) := by
    simpa only [sub_self] using truncMean_limit.sub_const shift
  simpa only [abs_zero] using ht.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1))

end KacChapterSeven
