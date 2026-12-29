import KacChapterSeven.LogSlope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def gaussCapFailure (n : ℕ) := {g : Path | ¬ ∀ i < n, |g i| ≤ (logHorizon n)^2}

theorem gaussCapFailure_meas (n : ℕ) : MeasurableSet (gaussCapFailure n) := by
  change MeasurableSet {g : Path | ∀ i < n, |g i| ≤ (logHorizon n)^2}ᶜ
  simp only [setOf_forall]
  exact (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (by fun_prop) measurable_const).compl

def pathLoss (n : ℕ) :=
  2*((n:ℝ)+2)^(-6:ℝ) + gaussianCoefficientMeasure.real (gaussCapFailure n)

theorem pathLoss_limit : Tendsto pathLoss atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*((n:ℝ)+2)^(-6:ℝ)) atTop (𝓝 0) := by
    have hx : Summable (fun n : ℕ => (n:ℝ)^(-6:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (((summable_nat_add_iff 2).mpr hx).mul_left (2:ℝ)).tendsto_atTop_zero
  have hg : Tendsto (fun n => gaussianCoefficientMeasure.real (gaussCapFailure n)) atTop (𝓝 0) := by
    apply measureReal_tendsto_zero_of_ae_eventually_notMem gaussCapFailure_meas
    obtain ⟨A,hA,h⟩ := ae_iidCoefficient_log_envelope hasAbsoluteExponentialMoment_standardGaussian
    rw [iidCoefficientMeasure_gaussian] at h
    filter_upwards [h] with g hg
    filter_upwards [hg,horizon_growth.eventually (eventually_ge_atTop A)] with n hn ha
    intro hfail
    apply hfail
    intro i hi
    apply (hn i hi.le).trans
    rw [sq]
    exact mul_le_mul ha (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by simp)) (horizon_pos n).le
  simpa only [add_zero] using ht.add hg

def controlFailure (n : ℕ) (U E : ℝ) :=
  {z : Path × Path | IntervalControl n U E z.1 z.2}ᶜ

theorem controlFailure_meas (n : ℕ) (U E : ℝ) : MeasurableSet (controlFailure n U E) := by
  apply MeasurableSet.compl
  simp only [IntervalControl,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (by unfold kacIntervalDifference; fun_prop) measurable_const

theorem remove_cap {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hb : BoundedUnit (logHorizon n) ν) {Q} (hQ : CoupledToGaussian ν Q)
    {A B U E : ℝ} (hu : A ≤ U) (he : B ≤ E)
    (h : Q.real (failedInterval (2*logHorizon n) n A B) ≤ 2*((n:ℝ)+2)^(-6:ℝ)) :
    Q.real (controlFailure n U E) ≤ pathLoss n := by
  letI := hQ.1
  have hx : MeasurePreserving Prod.fst Q (iidCoefficientMeasure ν) := ⟨measurable_fst,hQ.2.1⟩
  have hg : MeasurePreserving Prod.snd Q gaussianCoefficientMeasure := ⟨measurable_snd,hQ.2.2⟩
  have hv : ∀ᵐ z ∂Q, ∀ i : ℕ, |z.1 i| ≤ logHorizon n ^ 2 :=
    hx.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae hb.1)
  let F := failedInterval (2*logHorizon n) n A B
  have hm : controlFailure n U E ≤ᵐ[Q] ((F ∪ Prod.snd ⁻¹' gaussCapFailure n) : Set (Path × Path)) := by
    filter_upwards [hv] with z hz
    intro hbad
    by_cases hg' : z.2 ∈ gaussCapFailure n
    · exact Or.inr hg'
    left
    refine ⟨fun i hi => (abs_sub _ _).trans ?_,fun ht => ?_⟩
    · have hcap : ∀ i < n, |z.2 i| ≤ logHorizon n ^ 2 := not_not.mp hg'
      linarith only [hz i,hcap i hi]
    · apply hbad
      intro i j hi hj
      exact (ht i j hi hj).trans (add_le_add hu
        (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)))
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hm))
  apply (measureReal_union_le _ _).trans
  exact add_le_add h (hg.measureReal_preimage (gaussCapFailure_meas n).nullMeasurableSet).le

end KacChapterSeven
