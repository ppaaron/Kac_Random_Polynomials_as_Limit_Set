import KacSecondMomentLimitSet.HigherGaussianPathFrames
import KacSecondMomentLimitSet.UnitIntervalIntegration
import KacSecondMomentLimitSet.RandomIntegralExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def gaussianUnitJetIntegral (r : ℕ) (a : ℝ) (sample : ℕ → ℝ) : ℝ :=
  ∫ t, |iteratedDeriv r (fun u => gaussianRegularProcess u sample) (a + t)| ∂unitIntervalMeasure

theorem gaussianUnitJetIntegral_nonnegative (r : ℕ) (a : ℝ) (sample : ℕ → ℝ) :
    0 ≤ gaussianUnitJetIntegral r a sample := integral_nonneg (fun _ => abs_nonneg _)

theorem measurable_gaussianUnitJetIntegral (r : ℕ) (a : ℝ) :
    Measurable (gaussianUnitJetIntegral r a) := by
  have hJoint : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      |iteratedDeriv r (fun u => gaussianRegularProcess u p.2) (a + p.1)|) :=
    ((measurable_gaussianRegularHigherJet_joint r).comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)).abs
  exact ((hJoint.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := unitIntervalMeasure)).measurable

theorem gaussian_unit_jet_integral_frame_exponential_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : Fin m → ℕ), (∀ i, r i ≤ k) →
      ∀ (u : Fin m → ℝ) (L : ℝ), 0 < L → (∀ i, 0 < u i) →
      (∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) →
      Integrable (fun sample => Real.exp (∑ i, gaussianUnitJetIntegral (r i) (u i) sample)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp (∑ i, gaussianUnitJetIntegral (r i) (u i) sample) ∂gaussianCoefficientMeasure) ≤
        2 * (2 : ℝ) ^ m * Real.exp (C * (1 + 2 / L) * m / 2) := by
  obtain ⟨C, hC, hFrame⟩ := gaussian_higher_path_frame_exponential_bound k
  refine ⟨C, hC, ?_⟩
  intro m r hr u L hL hu hSep
  let f (p : ℝ × (ℕ → ℝ)) := ∑ i, |iteratedDeriv (r i) (fun t => gaussianRegularProcess t p.2) (u i + p.1)|
  have hJoint : Measurable f := Finset.measurable_sum _ (fun i _ =>
    ((measurable_gaussianRegularHigherJet_joint (r i)).comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)).abs)
  have hCont (sample : ℕ → ℝ) : Continuous (fun t => f (t, sample)) :=
    continuous_finset_sum _ (fun i _ =>
      ((continuous_gaussianRegularHigherJet (r i) sample).comp (continuous_const.add continuous_id)).abs)
  have hPath : ∀ᵐ sample ∂gaussianCoefficientMeasure,
      Integrable (fun t => f (t, sample)) unitIntervalMeasure ∧
      Integrable (fun t => Real.exp (f (t, sample))) unitIntervalMeasure :=
    ae_of_all _ (fun sample => ⟨continuous_integrable_unitInterval (hCont sample),
      continuous_integrable_unitInterval (Real.continuous_exp.comp (hCont sample))⟩)
  have hPoint : ∀ᵐ t ∂unitIntervalMeasure,
      Integrable (fun sample => Real.exp (f (t, sample))) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp (f (t, sample)) ∂gaussianCoefficientMeasure) ≤
        2 * (2 : ℝ) ^ m * Real.exp (C * (1 + 2 / L) * m / 2) := by
    filter_upwards [unitIntervalMeasure_ae_mem] with t ht
    have hShift (i j : Fin m) : (u i + t) - (u j + t) = u i - u j := by ring
    exact hFrame m r hr (fun i => u i + t) L hL (fun i => by linarith only [hu i, ht.1])
      (fun i j => by rw [hShift]; exact hSep i j)
  have hh := random_probability_integral_exponential_bound f hJoint.aestronglyMeasurable hPath
    (2 * (2 : ℝ) ^ m * Real.exp (C * (1 + 2 / L) * m / 2)) hPoint
  have hEq (sample : ℕ → ℝ) : (∫ t, f (t, sample) ∂unitIntervalMeasure) =
      ∑ i, gaussianUnitJetIntegral (r i) (u i) sample := by
    rw [show (fun t => f (t, sample)) =
      (fun t => ∑ i, |iteratedDeriv (r i) (fun x => gaussianRegularProcess x sample) (u i + t)|) from rfl]
    have hI (i : Fin m) : Integrable
        (fun t => |iteratedDeriv (r i) (fun x => gaussianRegularProcess x sample) (u i + t)|) unitIntervalMeasure :=
      continuous_integrable_unitInterval
        (((continuous_gaussianRegularHigherJet (r i) sample).comp (continuous_const.add continuous_id)).abs)
    exact integral_finset_sum univ (fun i _ => hI i)
  simpa only [hEq] using hh

end KacSecondMomentLimitSet
