import KacLimitSet2611.L2RandomMoments

/-! Gaussian finite sums in L2 and a finite-dimensional Gaussian criterion.
The criterion checks every real linear combination, not merely each marginal. -/

open MeasureTheory ProbabilityTheory Finset

namespace KacLimitSet2611

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem gaussianL2_sum_independent {ι : Type*} [Fintype ι] (G : ι → Lp ℝ 2 μ)
    (hG : ∀ i, HasGaussianLaw (G i) μ)
    (hI : iIndepFun (fun i => (G i : Ω → ℝ)) μ) (a : ι → ℝ) :
    HasGaussianLaw (∑ i, a i • G i : Lp ℝ 2 μ) μ := by
  have hi : iIndepFun (fun i ω => a i * G i ω) μ :=
    hI.comp (fun i x => a i * x) (fun _ => measurable_const.mul measurable_id)
  have hg : ∀ i, HasGaussianLaw (fun ω => a i * G i ω) μ := by
    intro i
    exact (hG i).fun_smul (a i)
  exact (iIndepFun.hasGaussianLaw_fun_sum hg hi).congr
    (l2_weighted_finset_sum_ae univ a G).symm

omit [IsProbabilityMeasure μ] in
theorem gaussianL2_range_sum (G : ℕ → Lp ℝ 2 μ)
    (hG : ∀ n, HasGaussianLaw (G n) μ)
    (hI : iIndepFun (fun n => (G n : Ω → ℝ)) μ) (a : ℕ → ℝ) (N : ℕ) :
    HasGaussianLaw (∑ n ∈ range N, a n • G n : Lp ℝ 2 μ) μ := by
  have hi := hI.precomp (g := (fun n : Fin N => (n : ℕ))) Fin.val_injective
  have h := gaussianL2_sum_independent (fun n : Fin N => G n)
    (fun n => hG n) hi (fun n => a n)
  rw [← Fin.sum_univ_eq_sum_range (fun n => a n • G n) N]
  exact h

omit [IsProbabilityMeasure μ] in
theorem real_linearForm_pi_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  classical
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) L x]
  apply sum_congr rfl
  intro i _
  simpa only [smul_eq_mul, mul_one, mul_comm] using
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)).map_smul (x i) (1 : ℝ)

omit [IsProbabilityMeasure μ] in
theorem gaussian_pi_of_linearCombinations {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ)
    (hm : ∀ i, AEMeasurable (X i) μ)
    (h : ∀ c : ι → ℝ, HasGaussianLaw (fun ω => ∑ i, c i * X i ω) μ) :
    HasGaussianLaw (fun ω i => X i ω) μ := by
  classical
  constructor
  apply isGaussian_of_isGaussian_map
  intro L
  have hL : HasGaussianLaw (fun ω => L (fun i => X i ω)) μ := by
    convert h (fun i => L (Pi.single i 1)) using 1
    funext ω
    exact real_linearForm_pi_eq_sum L (fun i => X i ω)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (aemeasurable_pi_iff.mpr hm)]
  exact hL.isGaussian_map

end KacLimitSet2611
