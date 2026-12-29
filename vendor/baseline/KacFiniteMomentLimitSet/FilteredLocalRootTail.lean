import KacFiniteMomentLimitSet.FilteredEnvelopeExponential
import KacFiniteMomentLimitSet.SquareRootSamplingBudget
import KacFiniteMomentLimitSet.SingleCellJensenBudget
import KacFiniteMomentLimitSet.PerturbedSingleCell
import KacFiniteMomentLimitSet.PerturbationCellGeometry
import KacFiniteMomentLimitSet.FilteredSamplingSmallBall

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Filter Set Metric Complex
open scoped Topology

namespace KacFiniteMomentLimitSet

def filteredLocalPerturbationCountEvent (P : ℝ[X]) (u L rH c : ℝ) (h : ℕ) : Set (ℕ → ℝ) :=
  {sample | ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube u (u + L) rH) ∧
    (∀ z ∈ closedRealTube u (u + L) rH, ‖H z‖ ≤ Real.exp (-c * (h : ℝ))) ∧
    (¬ RegularAnalyticRealInterval (filteredGaussianComplexProcess P sample + H) u (u + L) ∨
      (h : ℝ) ≤ (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) u (u + L) : ℝ))}

theorem filtered_gaussian_local_perturbation_count_tail (k : ℕ) {rH : ℝ} (hrH : 0 < rH) :
    ∃ L c d B : ℝ, 0 < L ∧ L ≤ 1 ∧ 0 < c ∧ 0 < d ∧ 0 < B ∧
      ∀ᶠ h : ℕ in atTop, ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u : ℝ, 2 ≤ u →
        gaussianCoefficientMeasure.real (filteredLocalPerturbationCountEvent P u L rH c h) ≤
          B * Real.exp (-d * ((h : ℝ) * Real.sqrt (h : ℝ))) := by
  classical
  obtain ⟨rG, M, hrG, _, hM, hEnvelope⟩ := filteredGaussianComplexProcess_exponential_envelope k
  obtain ⟨rA, hrA, _, hAnalytic⟩ := filteredGaussianComplexProcess_uniform_analytic k
  obtain ⟨R, L, _, hL, hL₁, hRadius, hRG, hRA, hRH, _⟩ :=
    perturbation_cell_geometry hrG hrA hrH (by norm_num : (0 : ℝ) < 1) 0
  let ell : ℝ := Real.log (R / (2 * L))
  have hell : 0 < ell := Real.log_pos ((one_lt_div (mul_pos (by norm_num) hL)).mpr hRadius)
  let c : ℝ := ell / 4
  have hc : 0 < c := div_pos hell (by norm_num)
  let d : ℝ := min (c / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨A, hA, hBox⟩ := filteredGaussian_short_cell_small_box k
  refine ⟨L, c, d, M + 1, hL, hL₁, hc, hd, by linarith only [hM], ?_⟩
  filter_upwards [eventually_square_root_sampling_exponential hA hL hc,
    eventually_single_cell_jensen_budget hell, eventually_ge_atTop (1 : ℕ)] with h hSample hJensen hh
  intro P hP hDegree u hu
  let s : ℕ := squareRootCellSampleNumber h
  have hH : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  let env (sample : ℕ → ℝ) : ℝ := filteredComplexCircleEnvelope P u rG sample
  let big : Set (ℕ → ℝ) := {sample | (h : ℝ) ^ 2 < env sample}
  let small : Set (ℕ → ℝ) := {sample | ∀ j : Fin s,
    |filteredGaussianProcess P (gaussianShortCellGrid u L s j) sample| ≤ 2 * Real.exp (-c * (h : ℝ))}
  have hSmallProb : gaussianCoefficientMeasure.real small ≤
      Real.exp (-(c / 2) * ((h : ℝ) * Real.sqrt (h : ℝ))) := by
    have hBoxBound := hBox P hP hDegree u L hu hL hL₁ s (2 * Real.exp (-c * (h : ℝ))) (by positivity)
    rw [show 2 * (2 * Real.exp (-c * (h : ℝ))) = 4 * Real.exp (-c * (h : ℝ)) by ring] at hBoxBound
    exact hBoxBound.trans hSample
  have hExpInt : Integrable (fun sample => Real.exp ((1 / 4 : ℝ) * env sample)) gaussianCoefficientMeasure := by
    simpa only [env, div_eq_mul_inv, one_div, mul_comm, one_mul] using (hEnvelope P hP hDegree u hu).2.1
  have hMGF : mgf env gaussianCoefficientMeasure (1 / 4 : ℝ) ≤ M := by
    simpa only [mgf, env, div_eq_mul_inv, one_div, mul_comm, one_mul] using (hEnvelope P hP hDegree u hu).2.2
  have hBigProb : gaussianCoefficientMeasure.real big ≤ M * Real.exp (-((h : ℝ) ^ 2) / 4) := by
    have hMarkov := measure_ge_le_exp_mul_mgf (X := env) ((h : ℝ) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hExpInt
    have hSub : big ⊆ {sample | (h : ℝ) ^ 2 ≤ env sample} := by
      intro sample hsample
      exact (show (h : ℝ) ^ 2 < env sample from hsample).le
    calc
      _ ≤ gaussianCoefficientMeasure.real {sample | (h : ℝ) ^ 2 ≤ env sample} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (h : ℝ) ^ 2) * mgf env gaussianCoefficientMeasure (1 / 4 : ℝ) := hMarkov
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (h : ℝ) ^ 2) * M := mul_le_mul_of_nonneg_left hMGF (Real.exp_pos _).le
      _ = _ := by rw [show -(1 / 4 : ℝ) * (h : ℝ) ^ 2 = -((h : ℝ) ^ 2) / 4 by ring, mul_comm]
  have hSub : filteredLocalPerturbationCountEvent P u L rH c h ≤ᵐ[gaussianCoefficientMeasure]
      (big ∪ small : Set (ℕ → ℝ)) := by
    filter_upwards [hAnalytic, (hEnvelope P hP hDegree u hu).1] with sample hAnalytic hEnv
    intro hBad
    by_cases hBig : sample ∈ big
    · exact Or.inl hBig
    · by_cases hSmall : sample ∈ small
      · exact Or.inr hSmall
      · obtain ⟨H, hHAnalytic, hHBound, hAlternative⟩ := hBad
        have hNot : ¬ ∀ j : Fin s, |filteredGaussianProcess P (gaussianShortCellGrid u L s j) sample| ≤
            2 * Real.exp (-c * (h : ℝ)) := hSmall
        push Not at hNot
        obtain ⟨j, hj⟩ := hNot
        have hCenter : 2 * Real.exp (-c * (h : ℝ)) ≤
            ‖filteredGaussianComplexProcess P sample (gaussianShortCellGrid u L s j : ℂ)‖ := by
          simpa only [filteredGaussianComplexProcess_ofReal, Complex.norm_real, Real.norm_eq_abs] using hj.le
        have hEnvBound : env sample ≤ (h : ℝ) ^ 2 := le_of_not_gt hBig
        have hδ : Real.exp (-c * (h : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg h))
        have hResult := perturbed_single_cell_count_bound hL (gaussianShortCellGrid_mem hL.le s j) hRadius hRG hRA hRH
          (sq_nonneg (h : ℝ)) hδ le_rfl (Real.exp_pos (-c * (h : ℝ)))
          (fun z hz => hAnalytic P hP hDegree u hu z hz)
          (fun z hz => (hEnv z hz).trans hEnvBound) hHAnalytic hHBound hCenter
        have hCount : (h : ℝ) ≤ (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) u (u + L) : ℝ) :=
          hAlternative.resolve_left (not_not.mpr hResult.1)
        have hStrict : (analyticRealIntervalMultiplicity (filteredGaussianComplexProcess P sample + H) u (u + L) : ℝ) < (h : ℝ) :=
          hResult.2.trans_lt hJensen
        exact False.elim ((not_lt_of_ge hCount) hStrict)
  have hRoot : Real.sqrt (h : ℝ) ≤ (h : ℝ) := Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _, by nlinarith only [hH, mul_nonneg (sub_nonneg.mpr hH) (Nat.cast_nonneg (α := ℝ) h)]⟩
  have hScale : d * ((h : ℝ) * Real.sqrt (h : ℝ)) ≤ (h : ℝ) ^ 2 / 4 := by
    have hOne := mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg (α := ℝ) h)
    have hTwo := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (1 / 4))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Real.sqrt_nonneg (h : ℝ)))
    nlinarith only [hOne, hTwo]
  have hSmallScale : Real.exp (-(c / 2) * ((h : ℝ) * Real.sqrt (h : ℝ))) ≤
      Real.exp (-d * ((h : ℝ) * Real.sqrt (h : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hCompare := mul_le_mul_of_nonneg_right (show d ≤ c / 2 from min_le_left _ _)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Real.sqrt_nonneg (h : ℝ)))
    nlinarith only [hCompare]
  calc
    _ ≤ gaussianCoefficientMeasure.real (big ∪ small) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ ≤ gaussianCoefficientMeasure.real big + gaussianCoefficientMeasure.real small := measureReal_union_le big small
    _ ≤ M * Real.exp (-((h : ℝ) ^ 2) / 4) +
        Real.exp (-(c / 2) * ((h : ℝ) * Real.sqrt (h : ℝ))) := add_le_add hBigProb hSmallProb
    _ ≤ M * Real.exp (-d * ((h : ℝ) * Real.sqrt (h : ℝ))) +
        Real.exp (-d * ((h : ℝ) * Real.sqrt (h : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hScale])) hM.le) hSmallScale
    _ = _ := by ring

end KacFiniteMomentLimitSet
