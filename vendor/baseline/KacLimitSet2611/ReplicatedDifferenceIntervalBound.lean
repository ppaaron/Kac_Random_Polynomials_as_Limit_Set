import KacLimitSet2611.SymmetricSumConcentration
import KacLimitSet2611.ShortIntervalScale

/-! The scalar replication bound applies to arbitrary interval widths. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def replicatedDifferenceMeasure (ν : Measure ℝ) (k : ℕ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : Fin k => coefficientDifferenceMeasure ν)).map
    (fun x : Fin k → ℝ => ∑ j : Fin k,x j)

theorem replicatedDifferenceMeasure_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (replicatedDifferenceMeasure ν k) := by
  letI : IsProbabilityMeasure (coefficientDifferenceMeasure ν) := coefficientDifferenceMeasure_probability ν
  refine ⟨?_⟩
  unfold replicatedDifferenceMeasure
  rw [Measure.map_apply (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j))
    MeasurableSet.univ,preimage_univ,measure_univ]

theorem measureReal_replicatedDifference_mem_interval_le {k : ℕ} (hk : 0 < k)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {r p : ℝ} (hr : 0 < r) (hp₀ : 0 < p) (hp₁ : p≤1)
    (h : ∀ a : ℝ, ν.real (Icc (a-r) (a+r))≤1-p) (a w : ℝ) (hw : 0 ≤ w) :
    (replicatedDifferenceMeasure ν k).real (Icc a (a+w)) ≤
      (1+w/(2*r))*(5/Real.sqrt ((k:ℝ)*p)) := by
  letI : IsProbabilityMeasure (replicatedDifferenceMeasure ν k) := replicatedDifferenceMeasure_probability ν k
  let C := 5/Real.sqrt ((k:ℝ)*p)
  have hC : 0 ≤ C := by unfold C; positivity
  have hs (b : ℝ) : (replicatedDifferenceMeasure ν k).real (Icc b (b+2*r)) ≤ C := by
    unfold replicatedDifferenceMeasure
    rw [measureReal_def,Measure.map_apply (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j))
      measurableSet_Icc]
    exact (measureReal_replicated_coefficient_differences_mem_shortInterval_le (k:=k) hr.le hp₀.le hp₁ h b).trans
      (exp_add_integer_count_inv_sqrt_le (mul_pos (Nat.cast_pos.mpr hk) hp₀))
  exact measureReal_mem_Icc_le_of_shortInterval_bound id (by positivity : 0 < 2*r) hC hs a w hw

end KacLimitSet2611
