import KacSecondMomentLimitSet.PreservingRealMoments
import KacSecondMomentLimitSet.FiniteGaussianProductLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KacSecondMomentLimitSet

theorem finite_pair_mean_covariance_tendsto
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {μ : Measure (ι → ℝ)} {ν : Measure (κ → ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ι → ℝ) (Y : ℕ → Ω → κ → ℝ)
    (hX : ∀ n, MeasurePreserving (X n) P μ) (hY : ∀ n, MeasurePreserving (Y n) P ν)
    (hμ : ∀ i : ι, MemLp (fun x : ι → ℝ => x i) 2 μ)
    (hν : ∀ j : κ, MemLp (fun y : κ → ℝ => y j) 2 ν)
    (hCross : ∀ i j, Tendsto (fun n => covariance (fun ω => X n ω i) (fun ω => Y n ω j) P) atTop (𝓝 0)) :
    (∀ i : ι ⊕ κ, Tendsto (fun n => ∫ ω, Sum.elim (X n ω) (Y n ω) i ∂ P) atTop
      (𝓝 (∫ p : (ι → ℝ) × (κ → ℝ), Sum.elim p.1 p.2 i ∂ μ.prod ν))) ∧
    (∀ i j : ι ⊕ κ, Tendsto (fun n => covariance
      (fun ω => Sum.elim (X n ω) (Y n ω) i) (fun ω => Sum.elim (X n ω) (Y n ω) j) P) atTop
      (𝓝 (covariance (fun p : (ι → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2 i)
        (fun p => Sum.elim p.1 p.2 j) (μ.prod ν)))) := by
  have hFst := measurePreserving_fst (μ := μ) (ν := ν)
  have hSnd := measurePreserving_snd (μ := μ) (ν := ν)
  have hMeanX (n : ℕ) (i : ι) : (∫ ω, X n ω i ∂ P) = ∫ x : ι → ℝ, x i ∂ μ :=
    integral_comp_preserving_measurable (hX n) _ (measurable_pi_apply i)
  have hMeanY (n : ℕ) (j : κ) : (∫ ω, Y n ω j ∂ P) = ∫ y : κ → ℝ, y j ∂ ν :=
    integral_comp_preserving_measurable (hY n) _ (measurable_pi_apply j)
  have hMeanX₀ (i : ι) : (∫ p : (ι → ℝ) × (κ → ℝ), p.1 i ∂ μ.prod ν) = ∫ x : ι → ℝ, x i ∂ μ :=
    integral_comp_preserving_measurable hFst _ (measurable_pi_apply i)
  have hMeanY₀ (j : κ) : (∫ p : (ι → ℝ) × (κ → ℝ), p.2 j ∂ μ.prod ν) = ∫ y : κ → ℝ, y j ∂ ν :=
    integral_comp_preserving_measurable hSnd _ (measurable_pi_apply j)
  have hCovX (n : ℕ) (i j : ι) : covariance (fun ω => X n ω i) (fun ω => X n ω j) P =
      covariance (fun x : ι → ℝ => x i) (fun x => x j) μ :=
    covariance_comp_preserving_measurable (hX n) _ _ (measurable_pi_apply i) (measurable_pi_apply j)
  have hCovY (n : ℕ) (i j : κ) : covariance (fun ω => Y n ω i) (fun ω => Y n ω j) P =
      covariance (fun y : κ → ℝ => y i) (fun y => y j) ν :=
    covariance_comp_preserving_measurable (hY n) _ _ (measurable_pi_apply i) (measurable_pi_apply j)
  have hCovX₀ (i j : ι) : covariance (fun p : (ι → ℝ) × (κ → ℝ) => p.1 i) (fun p => p.1 j) (μ.prod ν) =
      covariance (fun x : ι → ℝ => x i) (fun x => x j) μ :=
    covariance_comp_preserving_measurable hFst _ _ (measurable_pi_apply i) (measurable_pi_apply j)
  have hCovY₀ (i j : κ) : covariance (fun p : (ι → ℝ) × (κ → ℝ) => p.2 i) (fun p => p.2 j) (μ.prod ν) =
      covariance (fun y : κ → ℝ => y i) (fun y => y j) ν :=
    covariance_comp_preserving_measurable hSnd _ _ (measurable_pi_apply i) (measurable_pi_apply j)
  have hCross₀ (i : ι) (j : κ) : covariance (fun p : (ι → ℝ) × (κ → ℝ) => p.1 i) (fun p => p.2 j) (μ.prod ν) = 0 :=
    covariance_fst_snd_prod (hμ i) (hν j)
  constructor
  · intro i
    cases i with
    | inl i => simpa only [Sum.elim_inl,hMeanX,hMeanX₀] using (tendsto_const_nhds (x := ∫ x : ι → ℝ, x i ∂ μ) (f := atTop))
    | inr j => simpa only [Sum.elim_inr,hMeanY,hMeanY₀] using (tendsto_const_nhds (x := ∫ y : κ → ℝ, y j ∂ ν) (f := atTop))
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa only [Sum.elim_inl,hCovX,hCovX₀] using
          (tendsto_const_nhds (x := covariance (fun x : ι → ℝ => x i) (fun x => x j) μ) (f := atTop))
      | inr j => simpa only [Sum.elim_inl,Sum.elim_inr,hCross₀] using hCross i j
    | inr i =>
      cases j with
      | inl j =>
        have hReverse (n : ℕ) : covariance (fun ω => Y n ω i) (fun ω => X n ω j) P =
            covariance (fun ω => X n ω j) (fun ω => Y n ω i) P := covariance_comm _ _
        have hReverse₀ : covariance (fun p : (ι → ℝ) × (κ → ℝ) => p.2 i) (fun p => p.1 j) (μ.prod ν) = 0 := by
          rw [covariance_comm]
          exact hCross₀ j i
        simpa only [Sum.elim_inl,Sum.elim_inr,hReverse,hReverse₀] using hCross j i
      | inr j => simpa only [Sum.elim_inr,hCovY,hCovY₀] using
          (tendsto_const_nhds (x := covariance (fun y : κ → ℝ => y i) (fun y => y j) ν) (f := atTop))

end KacSecondMomentLimitSet
