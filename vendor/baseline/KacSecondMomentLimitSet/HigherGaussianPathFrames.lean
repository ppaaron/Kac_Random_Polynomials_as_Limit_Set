import KacSecondMomentLimitSet.HigherGaussianFrameBounds
import KacSecondMomentLimitSet.HigherJetPathBridge

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 KacFiniteMomentLimitSet Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_higher_path_frame_exponential_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : Fin m → ℕ), (∀ i, r i ≤ k) →
      ∀ (u : Fin m → ℝ) (L : ℝ), 0 < L → (∀ i, 0 < u i) →
      (∀ i j, L * |(i.val : ℝ) - (j.val : ℝ)| ≤ |u i - u j|) →
      Integrable (fun sample => Real.exp (∑ i, |iteratedDeriv (r i)
        (fun t => gaussianRegularProcess t sample) (u i)|)) gaussianCoefficientMeasure ∧
      (∫ sample, Real.exp (∑ i, |iteratedDeriv (r i)
        (fun t => gaussianRegularProcess t sample) (u i)|) ∂gaussianCoefficientMeasure) ≤
        2 * (2 : ℝ) ^ m * Real.exp (C * (1 + 2 / L) * m / 2) := by
  obtain ⟨C, hC, hFrame⟩ := gaussian_higher_jet_frame_exponential_bound k
  refine ⟨C, hC, ?_⟩
  intro m r hr u L hL hu hSep
  have hAE : (fun sample => Real.exp (∑ i, |gaussianSechHigherJetL2 (r i) (u i) sample|)) =ᵐ[gaussianCoefficientMeasure]
      (fun sample => Real.exp (∑ i, |iteratedDeriv (r i) (fun t => gaussianRegularProcess t sample) (u i)|)) := by
    filter_upwards [ae_all_iff.mpr (fun i => gaussianSechHigherJetL2_ae_path (r i) (hu i))] with sample hsample
    congr 1
    apply sum_congr rfl
    intro i _
    rw [hsample i]
  have hh := hFrame m r hr u L hL hu hSep
  exact ⟨hh.1.congr hAE, (integral_congr_ae hAE).symm.trans_le hh.2⟩

theorem measurable_gaussianRegularHigherJet (r : ℕ) (u : ℝ) :
    Measurable (fun sample => iteratedDeriv r (fun t => gaussianRegularProcess t sample) u) :=
  (measurable_gaussianRegularHigherJet_joint r).comp (measurable_const.prodMk measurable_id)

theorem continuous_gaussianRegularHigherJet (r : ℕ) (sample : ℕ → ℝ) :
    Continuous (iteratedDeriv r (fun t => gaussianRegularProcess t sample)) :=
  (gaussianRegularProcess_contDiff_infty sample).continuous_iteratedDeriv r
    (WithTop.coe_le_coe.mpr le_top)

end KacSecondMomentLimitSet
