import KacChapterSeven.ExponentialMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem refresh_outer {ν : Measure ℝ} [IsProbabilityMeasure ν] (i : ℕ)
    {f : Path → ℝ} (hf : Integrable f (iidCoefficientMeasure ν)) :
    (∫ z, f z ∂iidCoefficientMeasure ν) =
      ∫ y, ∫ x, f (Function.update x i y) ∂iidCoefficientMeasure ν ∂ν := by
  rw [refresh_integral i hf]
  apply integral_integral_swap
  exact ((refresh_preserving ν i).integrable_comp hf.aestronglyMeasurable).mpr hf

def raceWin (s : Finset ℕ) (w : Path) (j : ℕ) :=
  {x : Path | ∀ i ∈ s.erase j, w i * (x j / w j) < x i}

theorem raceWin_meas (s : Finset ℕ) (w : Path) (j : ℕ) : MeasurableSet (raceWin s w j) := by
  simp only [raceWin,setOf_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    measurableSet_lt (measurable_const.mul ((measurable_pi_apply j).div_const _))
      (measurable_pi_apply i)))

def raceTest (s : Finset ℕ) (w : Path) (t : ℝ) :=
  ⋂ i ∈ s, (Function.eval i) ⁻¹' Ioi (w i*t)

theorem raceTest_meas (s : Finset ℕ) (w : Path) (t : ℝ) :
    MeasurableSet (raceTest s w t) :=
  MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    (measurable_pi_apply i) measurableSet_Ioi))

theorem raceTest_law (s : Finset ℕ) {w : Path} (hw : ∀ i, 0 < w i) {t : ℝ} (ht : 0 ≤ t) :
    clocks.real (raceTest s w t) = Real.exp (-((∑ i ∈ s, w i)*t)) := by
  rw [Measure.real,raceTest,clocks_indep.measure_inter_preimage_eq_mul s
    (sets := fun i => Ioi (w i*t)) (fun _ _ => measurableSet_Ioi),ENNReal.toReal_prod,
    Finset.sum_mul,←Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  change clocks.real (Function.eval i ⁻¹' Ioi (w i*t)) = _
  rw [(clock_law i).measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    markExp_tail (mul_nonneg (hw i).le ht)]

theorem refresh_win (s : Finset ℕ) (w x : Path) (j : ℕ) (z : ℝ) :
    Function.update x j z ∈ raceWin s w j ↔ x ∈ raceTest (s.erase j) w (z/w j) := by
  rw [raceTest,mem_iInter₂]
  simp only [raceWin,mem_setOf_eq,Function.update_self,mem_preimage,mem_Ioi,Function.eval]
  exact forall_congr' fun i => forall_congr' (fun hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])

theorem race_clock_integrable (j k : ℕ) : Integrable (fun z : Path => z j ^ k) clocks :=
  ((clock_law j).integrable_comp (markExp_moment k).aestronglyMeasurable).mpr (markExp_moment k)

end KacChapterSeven
