import KacLimitSet2611.MatrixGaussianDensity
import KacLimitSet2611.L2RandomMoments

/-! Identification of the law of a centered finite Gaussian vector by its covariance matrix. -/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators RealInnerProductSpace

namespace KacLimitSet2611

theorem gaussian_centered_vector_map_eq_multivariate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) μ)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = 0) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hc : ∀ i j, covariance (X i) (X j) μ = C i j) :
    μ.map (fun ω i => X i ω) =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map ofLp := by
  let G : Ω → EuclideanSpace ℝ ι := fun ω => toLp 2 (fun i => X i ω)
  let P := μ.map G
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ ι) C
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hG : HasGaussianLaw G μ := hX.map e.toContinuousLinearMap
  letI : IsGaussian P := hG.isGaussian_map
  letI : IsGaussian Q := inferInstanceAs (IsGaussian (multivariateGaussian (0 : EuclideanSpace ℝ ι) C))
  have hmean : (∫ x, x ∂P) = ∫ x, x ∂Q := by
    dsimp only [Q]
    rw [integral_id_multivariateGaussian]
    ext i
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    change L (∫ x, x ∂P) = 0
    rw [← L.integral_comp_comm (show Integrable (fun x : EuclideanSpace ℝ ι => x) P from
        IsGaussian.integrable_id),
      integral_map hG.aemeasurable (L.continuous.measurable.aestronglyMeasurable)]
    exact hm i
  let b := EuclideanSpace.basisFun ι ℝ
  have hb (i j : ι) : covarianceBilin P (b i) (b j) = covarianceBilin Q (b i) (b j) := by
    have hX2 : ∀ i, MemLp (X i) 2 μ := fun i => (hX.eval i).memLp_two
    rw [show covarianceBilin P (b i) (b j) = covariance (X i) (X j) μ from
      covarianceBilin_apply_basisFun hX2 i j, hc]
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    have he (k : ι) : (fun x : EuclideanSpace ℝ ι => ⟪b k, x⟫) = fun x => x.ofLp k :=
      funext (fun x => EuclideanSpace.basisFun_inner ι ℝ x k)
    rw [he i, he j]
    exact (covariance_eval_multivariateGaussian hC i j).symm
  have hcov : covarianceBilin P = covarianceBilin Q := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    exact b.toBasis.ext (fun j => hb i j)
  have hPQ : P = Q := IsGaussian.ext hmean hcov
  have he := congrArg (Measure.map (ofLp : EuclideanSpace ℝ ι → ι → ℝ)) hPQ
  change (μ.map G).map ofLp = _ at he
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hG.aemeasurable] at he
  exact he

end KacLimitSet2611
