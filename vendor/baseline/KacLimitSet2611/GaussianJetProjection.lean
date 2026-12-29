import KacLimitSet2611.GaussianDerivCovariance

/-! Projection onto each coefficient and the variance of a finite linear
combination of the actual values and derivatives. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace

namespace KacLimitSet2611

theorem gaussianJetL2_inner_coefficient (n : ℕ) (t : ℝ ⊕ ℝ) :
    ⟪gaussianCoefficientL2 n, gaussianJetL2 t⟫ = gaussianJetFeature t n := by
  have h := (tendsto_const_nhds (x := gaussianCoefficientL2 n)).inner (𝕜 := ℝ)
    (tendsto_gaussianJetL2_partial t)
  have he : ∀ᶠ N : ℕ in atTop, ⟪gaussianCoefficientL2 n,
      ∑ j ∈ range N, gaussianJetFeature t j • gaussianCoefficientL2 j⟫ = gaussianJetFeature t n := by
    filter_upwards [eventually_gt_atTop n] with N hN
    simp only [inner_sum, real_inner_smul_right, gaussianCoefficientL2_inner]
    rw [sum_eq_single_of_mem n (mem_range.mpr hN)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  exact tendsto_nhds_unique (h.congr' he) tendsto_const_nhds

noncomputable def gaussianJetCombinationL2 {ι : Type*} [Fintype ι]
    (u c d : ι → ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  (∑ i, c i • gaussianSechL2 (u i)) + ∑ i, d i • gaussianSechDerivL2 (u i)

theorem gaussianJetCombinationL2_inner {ι : Type*} [Fintype ι] (u c d : ι → ℝ) (n : ℕ) :
    ⟪gaussianCoefficientL2 n, gaussianJetCombinationL2 u c d⟫ =
      ∑ i, (c i * sechFeature n (u i) + d i * sechFeatureDeriv n (u i)) := by
  have hv (x : ℝ) : ⟪gaussianCoefficientL2 n, gaussianSechL2 x⟫ = sechFeature n x :=
    gaussianJetL2_inner_coefficient n (Sum.inl x)
  have hd (x : ℝ) : ⟪gaussianCoefficientL2 n, gaussianSechDerivL2 x⟫ = sechFeatureDeriv n x :=
    gaussianJetL2_inner_coefficient n (Sum.inr x)
  simp only [gaussianJetCombinationL2, inner_add_right, inner_sum, real_inner_smul_right, hv, hd]
  exact sum_add_distrib.symm

theorem gaussianJetCombinationL2_mean {ι : Type*} [Fintype ι] (u c d : ι → ℝ) :
    (∫ ω, gaussianJetCombinationL2 u c d ω ∂gaussianCoefficientMeasure) = 0 := by
  have hm (v : ℝ) : (∫ ω, gaussianSechL2 v ω ∂gaussianCoefficientMeasure) = 0 :=
    gaussianSechProcess_mean v
  rw [l2_integral_eq_inner_one, gaussianJetCombinationL2, inner_add_right]
  simp only [inner_sum, real_inner_smul_right, ← l2_integral_eq_inner_one, hm,
    gaussianSechDerivL2_mean, mul_zero, sum_const_zero, add_zero]

theorem gaussianJetCombinationL2_ae {ι : Type*} [Fintype ι] (u c d : ι → ℝ) :
    gaussianJetCombinationL2 u c d =ᵐ[gaussianCoefficientMeasure]
      fun ω => ∑ i, (c i * gaussianRegularProcess (u i) ω + d i * gaussianRegularDeriv (u i) ω) := by
  let A : Lp ℝ 2 gaussianCoefficientMeasure := ∑ i, c i • gaussianSechL2 (u i)
  let B : Lp ℝ 2 gaussianCoefficientMeasure := ∑ i, d i • gaussianSechDerivL2 (u i)
  filter_upwards [Lp.coeFn_add A B,
    l2_weighted_finset_sum_ae univ c (fun i => gaussianSechL2 (u i)),
    l2_weighted_finset_sum_ae univ d (fun i => gaussianSechDerivL2 (u i)),
    (Finset.eventually_all univ).mpr (fun i _ => gaussianSechL2_ae_regular (u i)),
    (Finset.eventually_all univ).mpr (fun i _ => gaussianSechDerivL2_ae_regular (u i))]
    with ω hAdd hA hB hX hD
  change (A+B) ω = _
  rw [hAdd, Pi.add_apply, show A ω = _ from hA, show B ω = _ from hB,
    ← Finset.sum_add_distrib]
  exact sum_congr rfl (fun i hi => by rw [hX i hi, hD i hi])

theorem gaussianJetCombination_variance_eq_norm_sq {ι : Type*} [Fintype ι] (u c d : ι → ℝ) :
    variance (fun ω => ∑ i, (c i * gaussianRegularProcess (u i) ω + d i * gaussianRegularDeriv (u i) ω))
      gaussianCoefficientMeasure = ‖gaussianJetCombinationL2 u c d‖ ^ 2 := by
  rw [← variance_congr (gaussianJetCombinationL2_ae u c d), l2_variance_eq,
    gaussianJetCombinationL2_mean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    real_inner_self_eq_norm_sq]

end KacLimitSet2611
