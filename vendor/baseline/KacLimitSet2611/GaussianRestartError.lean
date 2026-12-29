import KacLimitSet2611.GaussianDegreeRestart
import KacLimitSet2611.GaussianStationaryCounts
import KacLimitSet2611.GaussianZeroSeriesBridge

/-! The independent replacement has a small pointwise error wherever
the factor from the old coefficient tail is small. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KacLimitSet2611

theorem abs_tanh_le_one_sub_exp {t T : ℝ} (ht : |t| ≤ T) :
    |Real.tanh t| ≤ 1-Real.exp (-2*T) := by
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  have htT : |Real.tanh t| ≤ Real.tanh T := by
    refine abs_le.mpr ⟨?_,real_tanh_strictMono.monotone (abs_le.mp ht).2⟩
    rw [← Real.tanh_neg]
    exact real_tanh_strictMono.monotone (abs_le.mp ht).1
  apply htT.trans
  rw [Real.tanh_eq]
  have hden : 0 < Real.exp T+Real.exp (-T) := by positivity
  apply (div_le_iff₀ hden).mpr
  have hOne : Real.exp (-2*T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hEq : Real.exp (-2*T)*Real.exp T = Real.exp (-T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle := mul_le_mul_of_nonneg_right hOne (Real.exp_pos (-T)).le
  linarith [hEq]

private theorem integral_gaussianRegularProcess_sq (t : ℝ) :
    (∫ ω, (gaussianRegularProcess t ω)^2 ∂gaussianCoefficientMeasure) = 1 := by
  have h := gaussianRegularProcess_covariance t t
  unfold covariance at h
  simpa [gaussianRegularProcess_mean, sechCovariance, pow_two] using h

theorem gaussianDegreeRestart_value_error_bound (n : ℤ) (h : ℕ) (t ε r : ℝ)
    (hε : 0 < ε) (hr : |Real.tanh t| ≤ r) :
    (gaussianProductMeasure (ℤ ⊕ ℕ)).real {ω | ε <
      |gaussianDegreeProcess (n+(h:ℤ)) t (reindexCoefficients Sum.inl ω) -
        gaussianDegreeRestart n h ω t|} ≤ 4*(r^h)^2/ε^2 := by
  let μ := gaussianProductMeasure (ℤ ⊕ ℕ)
  let P := reindexCoefficients (degreePastIndex n)
  let Q := reindexCoefficients (Sum.inr : ℕ → ℤ ⊕ ℕ)
  let X (ω : (ℤ ⊕ ℕ) → ℝ) := gaussianRegularProcess t (P ω)
  let Y (ω : (ℤ ⊕ ℕ) → ℝ) := gaussianRegularProcess t (Q ω)
  let c := (Real.tanh t)^h
  let f (ω : (ℤ ⊕ ℕ) → ℝ) := (c*(X ω-Y ω))^2
  have hP : MeasurePreserving P μ gaussianCoefficientMeasure :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _ (degreePastIndex_injective n)⟩
  have hQ : MeasurePreserving Q μ gaussianCoefficientMeasure :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _ Sum.inr_injective⟩
  have hLp := (gaussianRegularProcess_standardLaw t).hasGaussianLaw.memLp_two
  have hlX : MemLp X 2 μ := hLp.comp_measurePreserving hP
  have hlY : MemLp Y 2 μ := hLp.comp_measurePreserving hQ
  have hD : Integrable (fun ω => (X ω-Y ω)^2) μ := (hlX.sub hlY).integrable_sq
  have hi : Integrable f μ := by simpa only [f, mul_pow] using hD.const_mul (c^2)
  have hE : (∫ ω, (X ω-Y ω)^2 ∂μ) ≤ 4 := by
    let F (ω : ℕ → ℝ) := (gaussianRegularProcess t ω)^2
    have hX := integral_map hP.aemeasurable
      (f := F) (hP.map_eq.symm ▸ hLp.integrable_sq.aestronglyMeasurable)
    have hY := integral_map hQ.aemeasurable
      (f := F) (hQ.map_eq.symm ▸ hLp.integrable_sq.aestronglyMeasurable)
    rw [hP.map_eq] at hX
    rw [hQ.map_eq] at hY
    have hx : (∫ ω, (X ω)^2 ∂μ) = 1 := hX.symm.trans (integral_gaussianRegularProcess_sq t)
    have hy : (∫ ω, (Y ω)^2 ∂μ) = 1 := hY.symm.trans (integral_gaussianRegularProcess_sq t)
    calc
      _ ≤ ∫ ω, (2:ℝ)*(X ω)^2+2*(Y ω)^2 ∂μ := by
        apply integral_mono hD ((hlX.integrable_sq.const_mul 2).add (hlY.integrable_sq.const_mul 2))
        intro ω
        change (X ω-Y ω)^2 ≤ 2*(X ω)^2+2*(Y ω)^2
        nlinarith [sq_nonneg (X ω+Y ω)]
      _ = _ := by
        rw [integral_add (hlX.integrable_sq.const_mul 2) (hlY.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul, hx, hy]
        norm_num
  have hc : c^2 ≤ (r^h)^2 := by
    rw [← sq_abs c, show |c| = |Real.tanh t|^h from abs_pow ..]
    have h := pow_le_pow_left₀ (abs_nonneg (Real.tanh t)) hr h
    exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h 2
  have hf : (∫ ω, f ω ∂μ) ≤ 4*(r^h)^2 := by
    simp only [f, mul_pow, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hE (sq_nonneg c)).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 4 by norm_num))
  let A := {ω | ε < |gaussianDegreeProcess (n+(h:ℤ)) t (reindexCoefficients Sum.inl ω) -
    gaussianDegreeRestart n h ω t|}
  let B := {ω | ε^2 ≤ f ω}
  have hsub : A ≤ᵐ[μ] B := by
    filter_upwards [gaussianDegreeRestart_difference_ae] with ω hω
    change (ε < |gaussianDegreeProcess (n+(h:ℤ)) t (reindexCoefficients Sum.inl ω) -
      gaussianDegreeRestart n h ω t|) → ε^2 ≤ f ω
    rw [hω n h t]
    intro hv
    have hv' : ε ≤ |c*(X ω-Y ω)| := hv.le
    simpa only [f, sq_abs] using pow_le_pow_left₀ hε.le hv' 2
  have hmeasure : μ.real A ≤ μ.real B :=
    ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae hsub)
  have hmarkov : ε^2*μ.real B ≤ ∫ ω, f ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) hi _
  change μ.real A ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hmeasure (sq_nonneg ε)).trans (hmarkov.trans hf)

end KacLimitSet2611
