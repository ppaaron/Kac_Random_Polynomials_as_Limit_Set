import KacSecondMomentLimitSet.GaussianLawConvergence
import KacLimitSet2611.GaussianFiniteLinear
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators InnerProductSpace

namespace KacSecondMomentLimitSet

theorem finite_gaussian_linear_mean_tendsto
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [Fintype ι]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (X : ℕ → ι → Ω → ℝ) (X₀ : ι → Ω₀ → ℝ)
    (hX : ∀ n i, Integrable (X n i) P) (hX₀ : ∀ i, Integrable (X₀ i) P₀)
    (hMean : ∀ i, Tendsto (fun n => ∫ ω, X n i ω ∂ P) atTop (𝓝 (∫ ω, X₀ i ω ∂ P₀)))
    (c : ι → ℝ) :
    Tendsto (fun n => ∫ ω, ∑ i, c i*X n i ω ∂ P) atTop (𝓝 (∫ ω, ∑ i, c i*X₀ i ω ∂ P₀)) := by
  have hM (n : ℕ) : (∫ ω, ∑ i, c i*X n i ω ∂ P) = ∑ i, c i*(∫ ω, X n i ω ∂ P) := by
    rw [integral_finset_sum _ (fun i _ => (hX n i).const_mul _)]
    simp only [integral_const_mul]
  have hM₀ : (∫ ω, ∑ i, c i*X₀ i ω ∂ P₀) = ∑ i, c i*(∫ ω, X₀ i ω ∂ P₀) := by
    rw [integral_finset_sum _ (fun i _ => (hX₀ i).const_mul _)]
    simp only [integral_const_mul]
  simp only [hM,hM₀]
  exact tendsto_finset_sum _ (fun i _ => (hMean i).const_mul (c i))

theorem finite_gaussian_linear_variance_tendsto
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [Fintype ι]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (X : ℕ → ι → Ω → ℝ) (X₀ : ι → Ω₀ → ℝ)
    (hX : ∀ n i, MemLp (X n i) 2 P) (hX₀ : ∀ i, MemLp (X₀ i) 2 P₀)
    (hCov : ∀ i j, Tendsto (fun n => covariance (X n i) (X n j) P) atTop (𝓝 (covariance (X₀ i) (X₀ j) P₀)))
    (c : ι → ℝ) :
    Tendsto (fun n => variance (fun ω => ∑ i, c i*X n i ω) P) atTop
      (𝓝 (variance (fun ω => ∑ i, c i*X₀ i ω) P₀)) := by
  have hV (n : ℕ) : variance (fun ω => ∑ i, c i*X n i ω) P =
      ∑ i, ∑ j, c i*(c j*covariance (X n i) (X n j) P) := by
    rw [variance_fun_sum (fun i => (hX n i).const_mul (c i))]
    simp only [covariance_const_mul_left,covariance_const_mul_right]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hV₀ : variance (fun ω => ∑ i, c i*X₀ i ω) P₀ =
      ∑ i, ∑ j, c i*(c j*covariance (X₀ i) (X₀ j) P₀) := by
    rw [variance_fun_sum (fun i => (hX₀ i).const_mul (c i))]
    simp only [covariance_const_mul_left,covariance_const_mul_right]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp only [hV,hV₀]
  exact tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ((hCov i j).const_mul (c j)).const_mul (c i)))

theorem finite_gaussian_laws_tendsto_of_moments
    {Ω Ω₀ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [Fintype ι]
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    (X : ℕ → ι → Ω → ℝ) (X₀ : ι → Ω₀ → ℝ)
    (hX : ∀ n, HasGaussianLaw (fun ω i => X n i ω) P) (hX₀ : HasGaussianLaw (fun ω i => X₀ i ω) P₀)
    (hMean : ∀ i, Tendsto (fun n => ∫ ω, X n i ω ∂ P) atTop (𝓝 (∫ ω, X₀ i ω ∂ P₀)))
    (hCov : ∀ i j, Tendsto (fun n => covariance (X n i) (X n j) P) atTop (𝓝 (covariance (X₀ i) (X₀ j) P₀))) :
    Tendsto (fun n => gaussianLawProbability ((hX n).toLp_pi 2)) atTop (𝓝 (gaussianLawProbability (hX₀.toLp_pi 2))) := by
  apply gaussian_laws_tendsto_of_linear_moments
    (fun n ω => WithLp.toLp 2 (fun i => X n i ω)) (fun ω => WithLp.toLp 2 (fun i => X₀ i ω))
    (fun n => (hX n).toLp_pi 2) (hX₀.toLp_pi 2)
  · intro t
    have hInner (n : ℕ) (ω : Ω) : ⟪t,WithLp.toLp 2 (fun i => X n i ω)⟫_ℝ = ∑ i, t i*X n i ω := by
      rw [PiLp.inner_apply]
      change (∑ i, X n i ω*t i) = ∑ i, t i*X n i ω
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hInner₀ (ω : Ω₀) : ⟪t,WithLp.toLp 2 (fun i => X₀ i ω)⟫_ℝ = ∑ i, t i*X₀ i ω := by
      rw [PiLp.inner_apply]
      change (∑ i, X₀ i ω*t i) = ∑ i, t i*X₀ i ω
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    simp only [hInner,hInner₀]
    exact finite_gaussian_linear_mean_tendsto X X₀ (fun n i => ((hX n).eval i).integrable)
      (fun i => (hX₀.eval i).integrable) hMean (fun i => t i)
  · intro t
    have hInner (n : ℕ) (ω : Ω) : ⟪t,WithLp.toLp 2 (fun i => X n i ω)⟫_ℝ = ∑ i, t i*X n i ω := by
      rw [PiLp.inner_apply]
      change (∑ i, X n i ω*t i) = ∑ i, t i*X n i ω
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have hInner₀ (ω : Ω₀) : ⟪t,WithLp.toLp 2 (fun i => X₀ i ω)⟫_ℝ = ∑ i, t i*X₀ i ω := by
      rw [PiLp.inner_apply]
      change (∑ i, X₀ i ω*t i) = ∑ i, t i*X₀ i ω
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    simp only [hInner,hInner₀]
    exact finite_gaussian_linear_variance_tendsto X X₀ (fun n i => ((hX n).eval i).memLp_two)
      (fun i => (hX₀.eval i).memLp_two) hCov (fun i => t i)

end KacSecondMomentLimitSet
