import KacLimitSet2611.GaussianHammersley

/-! The normalized intensity is continuous also when observation sites collide. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace KacLimitSet2611

theorem exists_bound_gaussianValueAbsProductMoment (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin n → ℝ, gaussianValueAbsProductMoment u ≤ C := by
  cases n with
  | zero =>
    exact ⟨1, zero_le_one, fun u => by simp [gaussianValueAbsProductMoment]⟩
  | succ n =>
    let M := ∫ x : ℝ, |x|^(n+1) ∂gaussianReal 0 1
    have hM : 0 ≤ M := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
    refine ⟨((n+1 : ℕ) : ℝ) * M, mul_nonneg (Nat.cast_nonneg _) hM, ?_⟩
    intro u
    let f (i : Fin (n+1)) (ω : ℕ → ℝ) := |gaussianRegularProcess (u i) ω|
    have hfi (i : Fin (n+1)) :
        Integrable (fun ω => (f i ω)^(n+1)) gaussianCoefficientMeasure := by
      have h := ((gaussianRegularValues_hasGaussianLaw u).eval i).memLp (ENNReal.natCast_ne_top (n+1))
      simpa only [f, Real.norm_eq_abs] using h.integrable_norm_pow (Nat.succ_ne_zero n)
    have hE (i : Fin (n+1)) : (∫ ω, (f i ω)^(n+1) ∂gaussianCoefficientMeasure) = M :=
      (gaussianRegularProcess_standardLaw (u i)).integral_comp
        ((continuous_abs.pow (n+1)).aestronglyMeasurable)
    have hp (ω : ℕ → ℝ) : (∏ i, f i ω) ≤ ∑ i, (f i ω)^(n+1) := by
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i => f i ω) Finset.univ_nonempty
      calc
        _ ≤ ∏ _ : Fin (n+1), f j ω := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hmax
        _ = (f j ω)^(n+1) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun i : Fin (n+1) => (f i ω)^(n+1))
          (fun _ _ => pow_nonneg (abs_nonneg _) _) hj
    calc
      _ ≤ ∫ ω, ∑ i, (f i ω)^(n+1) ∂gaussianCoefficientMeasure :=
        integral_mono (integrable_gaussianRegularValues_abs_product u)
          (integrable_finset_sum _ (fun i _ => hfi i)) hp
      _ = _ := by
        rw [integral_finset_sum _ (fun i _ => hfi i)]
        simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem continuous_sechCovarianceMatrix_det (n : ℕ) :
    Continuous (fun u : Fin n → ℝ => (sechCovarianceMatrix u).det) := by
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    (fun x => (analyticAt_real_tanh x).continuousAt)
  simp_rw [sechCovarianceMatrix_det_pair_product]
  exact continuous_finset_prod _ (fun i _ => continuous_finset_prod _ (fun j _ =>
    (ht.comp ((continuous_apply j).sub (continuous_apply i))).pow 2))

theorem continuous_gaussianHammersleyIntensity (n : ℕ) :
    Continuous (gaussianHammersleyIntensity : (Fin n → ℝ) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : Function.Injective u
  · have h : (gaussianSignChangeIntensity : (Fin n → ℝ) → ℝ) = gaussianHammersleyIntensity :=
      funext gaussianSignChangeIntensity_eq_hammersleyIntensity
    simpa only [h] using continuousAt_gaussianSignChangeIntensity u hu
  · obtain ⟨C, _, hbound⟩ := exists_bound_gaussianValueAbsProductMoment n
    let c := ((Real.sqrt (2 * Real.pi))⁻¹)^n
    let g (v : Fin n → ℝ) := c * Real.sqrt (sechCovarianceMatrix v).det * C
    have hd := sechCovarianceMatrix_det_eq_zero_of_not_injective u hu
    have hz : gaussianHammersleyIntensity u = 0 := by simp [gaussianHammersleyIntensity, hd]
    have hg : Continuous g :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_sechCovarianceMatrix_det n))).mul
        continuous_const
    have hgz : g u = 0 := by simp [g, hd]
    have hlim : Tendsto g (𝓝 u) (𝓝 0) := hgz ▸ hg.continuousAt
    change Tendsto gaussianHammersleyIntensity (𝓝 u) (𝓝 (gaussianHammersleyIntensity u))
    rw [hz]
    refine squeeze_zero (fun v => ?_) (fun v => ?_) hlim
    · rw [← gaussianSignChangeIntensity_eq_hammersleyIntensity v]
      exact gaussianSignChangeIntensity_nonneg v
    · exact mul_le_mul_of_nonneg_left (hbound v) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

end KacLimitSet2611
