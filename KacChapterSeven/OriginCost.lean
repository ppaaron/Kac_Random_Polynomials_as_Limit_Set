import KacChapterSeven.InwardDensity
import KacFiniteMomentLimitSet.GrowingCutOutlierCount

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def originBand (s : ℝ) (i : ℕ) := Real.exp s*((i:ℝ)+1)^2

def originException (s : ℝ) (i : ℕ) := {x : ℝ | originBand s i < |x|} ∪
    {x : ℝ | |x| < 1/originBand s i}

def originCost (ν : Measure ℝ) :=
  ((∫ x : ℝ, |x| ∂ν)+2) * ∑' i : ℕ, 1/((i:ℝ)+1)^2

theorem origin_exception_meas (s : ℝ) (i : ℕ) : MeasurableSet (originException s i) :=
  (measurableSet_lt measurable_const measurable_id.abs).union
    (measurableSet_lt measurable_id.abs measurable_const)

theorem origin_exception_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : Integrable (fun x : ℝ => x) ν) (hd : IntervalDensity ν) (s : ℝ) (i : ℕ) :
    Real.exp s * ν.real (originException s i) ≤
      ((∫ x : ℝ, |x| ∂ν)+2) * (1/((i:ℝ)+1)^2) := by
  let r := originBand s i
  have hr : 0 < r := by unfold r originBand; positivity
  have hb : ν.real {x : ℝ | |x| < 1/r} ≤ 2/r := by
    apply (measureReal_mono (μ:=ν) (s₁:={x : ℝ | |x| < 1/r}) (s₂:=Icc (-(1/r)) (1/r))
      (fun x hx => abs_le.mp (le_of_lt hx))).trans
    have ht : -(1/r) ≤ 1/r := neg_le_self (by positivity)
    rw [measureReal_def]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hd _ _ ht)).trans
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
    exact le_of_eq (by ring)
  have hu := measure_abs_gt_le_power_moment (by norm_num : (0:ℝ)<1) hr
    (by simpa only [Real.rpow_one] using hv.abs)
  simp only [Real.rpow_one] at hu
  unfold originException
  apply (mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hu hb))
    (Real.exp_pos s).le).trans_eq
  unfold r originBand
  field_simp

theorem origin_cost_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hv : Integrable (fun x : ℝ => x) ν) (hd : IntervalDensity ν) (s : ℝ) (n : ℕ) :
    (Real.exp s-1) * (∑ i ∈ Finset.range n, ν.real (originException s i)) ≤ originCost ν := by
  have hs : Summable (fun i : ℕ => 1/((i:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  apply (mul_le_mul_of_nonneg_right (sub_le_self (Real.exp s) zero_le_one)
    (Finset.sum_nonneg (fun _ _ => measureReal_nonneg))).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => origin_exception_bound hv hd s i)).trans
  rw [←Finset.mul_sum]
  have h : 0 ≤ ∫ x : ℝ, |x| ∂ν := integral_nonneg (fun _ => abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

end KacChapterSeven
