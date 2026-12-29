import KacSecondMomentLimitSet.FiniteGaussianPairMoments
import KacSecondMomentLimitSet.FiniteGaussianLawConvergence
import KacSecondMomentLimitSet.FixedMarginalRectangleConvergence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacSecondMomentLimitSet

theorem finite_gaussian_pair_event_probability_tendsto
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {μ : Measure (ι → ℝ)} {ν : Measure (κ → ℝ)}
    [IsProbabilityMeasure P] [IsGaussian μ] [IsGaussian ν]
    (X : ℕ → Ω → ι → ℝ) (Y : ℕ → Ω → κ → ℝ)
    (hX : ∀ n, MeasurePreserving (X n) P μ) (hY : ∀ n, MeasurePreserving (Y n) P ν)
    (hJoint : ∀ n, HasGaussianLaw (fun ω (i : ι ⊕ κ) => Sum.elim (X n ω) (Y n ω) i) P)
    (hCross : ∀ i j, Tendsto (fun n => covariance (fun ω => X n ω i) (fun ω => Y n ω j) P) atTop (𝓝 0))
    {A : Set (ι → ℝ)} {B : Set (κ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => P.real ((X n ⁻¹' A) ∩ (Y n ⁻¹' B))) atTop (𝓝 (μ.real A*ν.real B)) := by
  classical
  let Z (n : ℕ) (i : ι ⊕ κ) (ω : Ω) : ℝ := Sum.elim (X n ω) (Y n ω) i
  let Z₀ (i : ι ⊕ κ) (p : (ι → ℝ) × (κ → ℝ)) : ℝ := Sum.elim p.1 p.2 i
  have hRef : HasGaussianLaw (fun p i => Z₀ i p) (μ.prod ν) := independent_finite_gaussian_product_hasLaw
  have hμ (i : ι) : MemLp (fun x : ι → ℝ => x i) 2 μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).eval i |>.memLp_two
  have hν (j : κ) : MemLp (fun y : κ → ℝ => y j) 2 ν := (IsGaussian.hasGaussianLaw_id (μ := ν)).eval j |>.memLp_two
  have hMoments := finite_pair_mean_covariance_tendsto X Y hX hY hμ hν hCross
  have hWeak := finite_gaussian_laws_tendsto_of_moments Z Z₀ hJoint hRef hMoments.1 hMoments.2
  have hSplit : Continuous (splitEuclideanSum (ι := ι) (κ := κ)) := continuous_splitEuclideanSum
  let Q (n : ℕ) : ProbabilityMeasure ((ι → ℝ) × (κ → ℝ)) :=
    (gaussianLawProbability ((hJoint n).toLp_pi 2)).map hSplit.measurable.aemeasurable
  let Q₀ : ProbabilityMeasure ((ι → ℝ) × (κ → ℝ)) :=
    (gaussianLawProbability (hRef.toLp_pi 2)).map hSplit.measurable.aemeasurable
  have hMapped : Tendsto Q atTop (𝓝 Q₀) := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => gaussianLawProbability ((hJoint n).toLp_pi 2)) (gaussianLawProbability (hRef.toLp_pi 2)) hWeak hSplit
  have hPair (n : ℕ) : Measurable (fun ω => (X n ω,Y n ω)) := (hX n).measurable.prodMk (hY n).measurable
  have hQ (n : ℕ) : (Q n : Measure ((ι → ℝ) × (κ → ℝ))) = P.map (fun ω => (X n ω,Y n ω)) := by
    change (P.map (fun ω => WithLp.toLp 2 (fun i => Sum.elim (X n ω) (Y n ω) i))).map splitEuclideanSum = _
    rw [AEMeasurable.map_map_of_aemeasurable hSplit.measurable.aemeasurable ((hJoint n).toLp_pi 2).aemeasurable]
    rfl
  have hQ₀ : (Q₀ : Measure ((ι → ℝ) × (κ → ℝ))) = μ.prod ν := by
    change ((μ.prod ν).map (fun p => WithLp.toLp 2 (fun i => Z₀ i p))).map splitEuclideanSum = _
    rw [AEMeasurable.map_map_of_aemeasurable hSplit.measurable.aemeasurable (hRef.toLp_pi 2).aemeasurable]
    change (μ.prod ν).map id = μ.prod ν
    exact Measure.map_id
  have hFst (n : ℕ) : (Q n : Measure ((ι → ℝ) × (κ → ℝ))).map Prod.fst = μ := by
    rw [hQ,Measure.map_map measurable_fst (hPair n)]
    exact (hX n).map_eq
  have hSnd (n : ℕ) : (Q n : Measure ((ι → ℝ) × (κ → ℝ))).map Prod.snd = ν := by
    rw [hQ,Measure.map_map measurable_snd (hPair n)]
    exact (hY n).map_eq
  have hFst₀ : (Q₀ : Measure ((ι → ℝ) × (κ → ℝ))).map Prod.fst = μ := by
    rw [hQ₀]
    exact (measurePreserving_fst (μ := μ) (ν := ν)).map_eq
  have hSnd₀ : (Q₀ : Measure ((ι → ℝ) × (κ → ℝ))).map Prod.snd = ν := by
    rw [hQ₀]
    exact (measurePreserving_snd (μ := μ) (ν := ν)).map_eq
  have hResult := fixed_marginal_rectangle_probability_tendsto Q Q₀ hMapped hFst hSnd hFst₀ hSnd₀ hA hB
  have hEach (n : ℕ) : (Q n : Measure ((ι → ℝ) × (κ → ℝ))).real (A ×ˢ B) = P.real ((X n ⁻¹' A) ∩ (Y n ⁻¹' B)) := by
    rw [hQ,map_measureReal_apply (hPair n) (hA.prod hB)]
    rfl
  have hLimit : (Q₀ : Measure ((ι → ℝ) × (κ → ℝ))).real (A ×ˢ B) = μ.real A*ν.real B := by
    rw [hQ₀,measureReal_prod_prod]
  simpa only [hEach,hLimit] using hResult

end KacSecondMomentLimitSet
