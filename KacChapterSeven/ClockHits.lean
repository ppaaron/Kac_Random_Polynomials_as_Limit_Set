import KacChapterSeven.BackgroundAbel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def hitMass (n : ℕ) (w : ℝ) (x : Path) :=
  ∑ i ∈ Finset.range (n+1), (if x i ≤ w then (1:ℝ) else 0)

theorem hitMass_meas (n : ℕ) (w : ℝ) : Measurable (hitMass n w) :=
  Finset.measurable_fun_sum _ (fun i _ => Measurable.ite
    (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const measurable_const)

theorem clock_hit {w : ℝ} (hw : 0 ≤ w) (i : ℕ) : clocks.real {x | x i ≤ w} ≤ w := by
  change clocks.real (Function.eval i ⁻¹' Iic w) ≤ w
  rw [← compl_Ioi]
  rw [(clock_law i).measureReal_preimage measurableSet_Ioi.compl.nullMeasurableSet,
    measureReal_compl measurableSet_Ioi,probReal_univ,markExp_tail hw]
  linarith only [Real.add_one_le_exp (-w)]

theorem hitMass_bound {w : ℝ} (hw : 0 ≤ w) (n : ℕ) (b : ℝ) :
    b*clocks.real {x | b ≤ hitMass n w x} ≤ ((n:ℝ)+1)*w := by
  let f (i : ℕ) := {x : Path | x i ≤ w}.indicator (1 : Path → ℝ)
  have hm (i : ℕ) : MeasurableSet {x : Path | x i ≤ w} :=
    measurableSet_le (measurable_pi_apply _) measurable_const
  have hi (i : ℕ) : Integrable (f i) clocks := (integrable_const (1:ℝ)).indicator (hm i)
  have hp (x : Path) : 0 ≤ ∑ i ∈ Finset.range (n+1), f i x :=
    Finset.sum_nonneg (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all clocks hp)
    (integrable_finset_sum _ (fun i _ => hi i)) b
  rw [integral_finset_sum _ (fun i _ => hi i)] at h
  have hl (i : ℕ) : (∫ x, f i x ∂clocks) ≤ w := by
    unfold f
    rw [integral_indicator_one (hm i)]
    exact clock_hit hw i
  apply h.trans
  simpa using (Finset.sum_le_sum (s:=Finset.range (n+1)) (fun i _ => hl i))

end KacChapterSeven
