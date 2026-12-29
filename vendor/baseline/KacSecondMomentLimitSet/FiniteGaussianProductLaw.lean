import KacSecondMomentLimitSet.GaussianFiniteSamples

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KacSecondMomentLimitSet

noncomputable def joinFiniteVectors {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ((ι → ℝ) × (κ → ℝ)) →L[ℝ] ((ι ⊕ κ) → ℝ) :=
  ContinuousLinearMap.pi (fun i => match i with
    | Sum.inl j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
    | Sum.inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

theorem joinFiniteVectors_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : (ι → ℝ) × (κ → ℝ)) (i : ι ⊕ κ) : joinFiniteVectors p i = Sum.elim p.1 p.2 i := by
  cases i <;> rfl

theorem independent_finite_gaussian_product_hasLaw
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (ι → ℝ)} {ν : Measure (κ → ℝ)} [IsGaussian μ] [IsGaussian ν] :
    HasGaussianLaw (fun p (i : ι ⊕ κ) => Sum.elim p.1 p.2 i) (μ.prod ν) := by
  exact ((IsGaussian.hasGaussianLaw_id (μ := μ.prod ν)).map_fun joinFiniteVectors).congr
    (ae_of_all _ (fun p => funext (fun i => joinFiniteVectors_apply p i)))

noncomputable def splitEuclideanSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) : (ι → ℝ) × (κ → ℝ) :=
  (fun i => x (Sum.inl i),fun j => x (Sum.inr j))

theorem continuous_splitEuclideanSum {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (splitEuclideanSum (ι := ι) (κ := κ)) := by
  exact (continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : ι ⊕ κ => ℝ) (Sum.inl i))).prodMk
    (continuous_pi (fun j => PiLp.continuous_apply 2 (fun _ : ι ⊕ κ => ℝ) (Sum.inr j)))

end KacSecondMomentLimitSet
