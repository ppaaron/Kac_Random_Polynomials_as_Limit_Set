import KacChapterSeven.SignedControl
import KacChapterSeven.OutwardLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem truncMean_limit : Tendsto truncMean atTop (𝓝 shift) := by
  unfold truncMean shift
  apply tendsto_integral_of_dominated_convergence (fun x => ‖x‖)
  · exact fun k => (trim_meas _).aestronglyMeasurable
  · exact outwardY_first.norm
  · intro k
    filter_upwards with x
    unfold trim
    split <;> simp
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [scale_tendsto.eventually (eventually_ge_atTop |x|)] with k hk
    simp [trim,hk]

theorem offset_limit (x : ℝ) : Tendsto (fun k => truncOffset k x) atTop (𝓝 x) := by
  have ht := (tendsto_const_nhds (x := x+shift)).sub truncMean_limit
  rw [add_sub_cancel_right] at ht
  apply ht.congr'
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop |x+shift|)] with k hk
  simp [truncOffset,trim,hk]

def offsetSD (k : ℕ) := Real.sqrt (∫ x, truncOffset k x ^ 2 ∂outwardLaw)

theorem offset_integrable_sq (k : ℕ) :
    Integrable (fun x => truncOffset k x ^ 2) outwardLaw := by
  letI := outward_heavy.1
  refine Integrable.of_bound ((truncOffset_props k).1.pow_const 2).aestronglyMeasurable
    ((2*scale k)^2) (ae_of_all _ ?_)
  intro x
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((truncOffset_props k).2.1 _) _

theorem offsetSD_large : ∀ᶠ k in atTop, 1 ≤ offsetSD k := by
  let f (k : ℕ) (x : ℝ) := ENNReal.ofReal (truncOffset k x ^ 2)
  have hf (k : ℕ) : Measurable (f k) := ((truncOffset_props k).1.pow_const 2).ennreal_ofReal
  have he (x : ℝ) : liminf (fun k => f k x) atTop = ENNReal.ofReal (x^2) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp ((offset_limit x).pow 2)).liminf_eq
  have ht : (∫⁻ x, ENNReal.ofReal (x^2) ∂outwardLaw) = ∞ := by
    by_contra h
    apply outward_heavy.2.2.2.2
    exact ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun _ => sq_nonneg _))).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hh := lintegral_liminf_le (μ := outwardLaw) (u := atTop) hf
  simp_rw [he,ht] at hh
  filter_upwards [eventually_lt_of_lt_liminf ((ENNReal.ofReal_lt_top (r := 1)).trans_le hh)] with k hk
  have hq := ofReal_integral_eq_lintegral_ofReal (offset_integrable_sq k)
    (ae_of_all _ (fun _ => sq_nonneg _))
  have hs : 1 < ∫ x, truncOffset k x ^ 2 ∂outwardLaw := by
    by_contra! h
    exact hk.not_ge (hq.symm.trans_le (ENNReal.ofReal_le_ofReal h))
  exact Real.le_sqrt_of_sq_le (by simpa using hs.le)

end KacChapterSeven
