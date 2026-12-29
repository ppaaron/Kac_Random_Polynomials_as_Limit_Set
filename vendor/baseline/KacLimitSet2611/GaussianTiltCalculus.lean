import KacLimitSet2611.GaussianCenteredPartition
import KacLimitSet2611.PressureTilt

/-! Small changes of the scalar tilt and the integral estimates used
when imposing a finite set of count constraints. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem exists_kacPressure_tilt_increment {s a η : ℝ} (hs : 0 < s)
    (ha : deriv kacPressure s=a) (hη : 0 < η) :
    ∃ t, 0 < t ∧ t < s ∧ kacPressure (s+t) ≤ kacPressure s+(a+η)*t ∧
      kacPressure (s-t) ≤ kacPressure s-(a-η)*t := by
  have hd : HasDerivAt kacPressure a s :=
    ha ▸ (hasDerivAt_kacPressure hs.le).differentiableAt.hasDerivAt
  have he := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hd) hη
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp he
  let t := min (r/2) (s/2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
  have hts : t < s := (min_le_right _ _).trans_lt (by linarith)
  have hp := he (y := t) (by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using htr)
  have hn := he (y := -t) (by simpa only [Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht] using htr)
  simp only [Real.norm_eq_abs,smul_eq_mul,abs_neg,abs_of_pos ht] at hp hn
  rw [show s+(-t)=s-t by ring] at hn
  exact ⟨t,ht,hts,by linarith [(abs_le.mp hp).2],by linarith [(abs_le.mp hn).2]⟩

theorem integrable_exp_gaussianCenteredZeroCount {L : ℝ} (hL : 0 < L) (s : ℝ) :
    Integrable (fun ω => Real.exp (s*gaussianCenteredZeroCount L ω)) gaussianCoefficientMeasure := by
  let f (k : ℕ) := Real.exp (s*(k:ℝ))
  let X := gaussianIntervalZeroCount (-(L/2)) (L/2)
  let Y := gaussianIntervalZeroCount 0 L
  have hf : Measurable f := Measurable.of_discrete
  have hmap : gaussianCoefficientMeasure.map X=gaussianCoefficientMeasure.map Y := by
    have h := gaussianIntervalZeroCount_map_eq_length (show -(L/2) < L/2 by linarith)
    rw [show L/2- -(L/2)=L by ring] at h
    exact h
  change Integrable (f ∘ X) _
  rw [←integrable_map_measure hf.aestronglyMeasurable (measurable_gaussianIntervalZeroCount _ _).aemeasurable,
    hmap,integrable_map_measure hf.aestronglyMeasurable (measurable_gaussianIntervalZeroCount _ _).aemeasurable]
  exact integrable_exp_gaussianZeroCount L s

theorem integrable_exp_gaussianCenteredCount_add_tilt {L u : ℝ} (hL : 0 < L) (hu : u ≤ 1) (s t : ℝ) :
    Integrable (fun ω => Real.exp (s*gaussianCenteredZeroCount L ω+t*gaussianCenteredZeroCount (u*L) ω))
      gaussianCoefficientMeasure := by
  apply (integrable_exp_gaussianCenteredZeroCount hL (|s|+|t|)).mono'
  · apply Measurable.aestronglyMeasurable
    exact (((measurable_gaussianCenteredZeroCount L).const_mul s).add
      ((measurable_gaussianCenteredZeroCount (u*L)).const_mul t)).exp
  · apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    rw [add_mul]
    have hZ (x : ℝ) : 0 ≤ gaussianCenteredZeroCount x ω := Nat.cast_nonneg _
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self s) (hZ _))
      ((mul_le_mul_of_nonneg_right (le_abs_self t) (hZ _)).trans
        (mul_le_mul_of_nonneg_left (gaussianCenteredZeroCount_mono (by nlinarith) ω) (abs_nonneg t)))

theorem setIntegral_exp_le_exp_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable (fun ω => Real.exp (X ω)) μ)
    (hY : Integrable (fun ω => Real.exp (Y ω)) μ)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ} (h : ∀ ω ∈ A, X ω ≤ c+Y ω) :
    (∫ ω in A, Real.exp (X ω) ∂μ) ≤ Real.exp c*∫ ω, Real.exp (Y ω) ∂μ := by
  calc
    _ ≤ ∫ ω in A, Real.exp c * Real.exp (Y ω) ∂μ := by
      apply setIntegral_mono_on hX.integrableOn (hY.const_mul _).integrableOn hA
      intro ω hω
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (h ω hω)
    _ = Real.exp c*(∫ ω in A, Real.exp (Y ω) ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hY
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))) (Real.exp_pos _).le

theorem setIntegral_iUnion_fintype_le_of_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) (hp : ∀ ω, 0 ≤ f ω)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    (∫ ω in ⋃ i, A i, f ω ∂μ) ≤ ∑ i, ∫ ω in A i, f ω ∂μ := by
  classical
  rw [←integral_indicator (MeasurableSet.iUnion hA)]
  calc
    _ ≤ ∫ ω, ∑ i, (A i).indicator f ω ∂μ := by
      apply integral_mono (hf.indicator (MeasurableSet.iUnion hA))
        (integrable_finset_sum _ (fun i _ => hf.indicator (hA i)))
      intro ω
      have h₀ (i : ι) : 0 ≤ (A i).indicator f ω := by
        by_cases h : ω∈A i <;> simp [h,hp ω]
      by_cases h : ω∈⋃ i, A i
      · rw [Set.indicator_of_mem h]
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact (le_of_eq (indicator_of_mem hi f).symm).trans
          (Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i))
      · rw [indicator_of_notMem h]
        exact Finset.sum_nonneg (fun i _ => h₀ i)
    _ = _ := by rw [integral_finset_sum _ (fun i _ => hf.indicator (hA i))]
                exact Finset.sum_congr rfl fun i _ => integral_indicator (hA i)

end KacLimitSet2611
