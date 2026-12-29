import KacLimitSet2611.GaussianHammersleyContinuity
import KacLimitSet2611.GaussianHammersleyMoments
import KacLimitSet2611.GaussianStationaryCounts

/-! The probability of two distinct zeros in a short interval is bounded
by its second factorial moment, uniformly over the left endpoint. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace KacLimitSet2611

private theorem exists_bound_gaussianHammersleyIntensity (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin k → ℝ, gaussianHammersleyIntensity u ≤ C := by
  obtain ⟨C,hC,hb⟩ := exists_bound_gaussianValueAbsProductMoment k
  let c := ((Real.sqrt (2 * Real.pi))⁻¹)^k
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c*C, mul_nonneg hc hC, fun u => ?_⟩
  have hρ : Real.sqrt (sechCovarianceMatrix u).det ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (sechCovarianceMatrix_det_le_one u)
  unfold gaussianHammersleyIntensity
  calc
    _ ≤ c * Real.sqrt (sechCovarianceMatrix u).det * C :=
      mul_le_mul_of_nonneg_left (hb u) (mul_nonneg hc (Real.sqrt_nonneg _))
    _ ≤ c * 1 * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ hc) hC
    _ = _ := by ring

theorem exists_gaussianIntervalZeroCount_two_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a < b →
      gaussianCoefficientMeasure.real {ω | 2 ≤ gaussianIntervalZeroCount a b ω} ≤ C*(b-a)^2 := by
  obtain ⟨D,hD,hI⟩ := exists_bound_gaussianHammersleyIntensity 2
  refine ⟨D/2, by positivity, fun a b hab => ?_⟩
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab
  have hm : MeasurableSet (Ici (2 : ℕ)) := measurableSet_Ici
  have hA := congrArg (fun m : Measure ℕ => m.real (Ici (2 : ℕ)))
    (gaussianIntervalZeroCount_map_eq_length hab)
  simp only [Measure.real, Measure.map_apply (measurable_gaussianIntervalZeroCount _ _) hm] at hA
  change gaussianCoefficientMeasure.real {ω | 2 ≤ gaussianIntervalZeroCount a b ω} =
    gaussianCoefficientMeasure.real {ω | 2 ≤ gaussianIntervalZeroCount 0 L ω} at hA
  rw [hA]
  let f (ω : ℕ → ℝ) := ((gaussianIntervalZeroCount 0 L ω).descFactorial 2 : ℝ)
  have hf : Integrable f gaussianCoefficientMeasure := integrable_gaussianZeroCount_descFactorial L 2
  have hM := mul_meas_ge_le_integral_of_nonneg
    (f := f) (Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _)) hf 2
  have ht : {ω | 2 ≤ gaussianIntervalZeroCount 0 L ω} ⊆ {ω | (2:ℝ) ≤ f ω} := by
    intro ω hω
    have hn : (2 : ℝ) ≤ (gaussianIntervalZeroCount 0 L ω : ℝ) := by
      exact_mod_cast (show 2 ≤ gaussianIntervalZeroCount 0 L ω from hω)
    change (2:ℝ) ≤ (gaussianIntervalZeroCount 0 L ω).descFactorial 2
    rw [Nat.cast_descFactorial_two]
    nlinarith
  have hE : (∫ ω, f ω ∂gaussianCoefficientMeasure) ≤ D*L^2 := by
    dsimp only [f]
    rw [gaussian_factorialMoment_eq_hammersleyIntensity hL]
    let S := Icc (0 : Fin 2 → ℝ) (fun _ => L)
    change (∫ u in S, gaussianHammersleyIntensity u) ≤ _
    have hv : volume.real S = L^2 := by
      dsimp only [S, measureReal_def]
      rw [Pi.zero_def]
      rw [Real.volume_Icc_pi_toReal (fun _ => hL.le)]
      simp
    haveI : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    calc
      _ ≤ ∫ _ in S, D :=
        integral_mono (integrableOn_gaussianHammersleyIntensity_closedWindow hL 2)
          (integrable_const _) hI
      _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, hv, smul_eq_mul, mul_comm]
  have hmono := measureReal_mono (μ := gaussianCoefficientMeasure) ht
  change _ ≤ D/2*L^2
  linarith

end KacLimitSet2611
