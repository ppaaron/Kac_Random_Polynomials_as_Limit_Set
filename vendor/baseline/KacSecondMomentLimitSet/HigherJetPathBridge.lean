import KacFiniteMomentLimitSet.GaussianSechHigherJets
import KacLimitSet2611.GaussianDerivL2

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 KacFiniteMomentLimitSet Set Filter
open scoped Topology ContDiff

namespace KacSecondMomentLimitSet

theorem l2_derivative_ae_of_right_path_derivative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℝ → Lp ℝ 2 μ) (X : ℝ → Ω → ℝ) (u : ℝ) (d : Lp ℝ 2 μ)
    (hY : HasDerivAt Y d u) (hX : ∀ sample, DifferentiableAt ℝ (fun t => X t sample) u)
    (h : ∀ t, u ≤ t → Y t =ᵐ[μ] X t) :
    d =ᵐ[μ] fun sample => deriv (fun t => X t sample) u := by
  let Q (n : ℕ) := (differenceStep n)⁻¹ • (Y (u + differenceStep n) - Y u)
  have hQ : Tendsto Q atTop (𝓝 d) := tendsto_path_differenceQuotient hY
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have he (n : ℕ) : Q n =ᵐ[μ] fun sample =>
      (differenceStep n)⁻¹ • (X (u + differenceStep n) sample - X u sample) := by
    filter_upwards [Lp.coeFn_smul ((differenceStep n)⁻¹) (Y (u + differenceStep n) - Y u),
      Lp.coeFn_sub (Y (u + differenceStep n)) (Y u),
      h (u + differenceStep n) (le_add_of_nonneg_right (differenceStep_pos n).le), h u le_rfl]
      with sample hsm hsub h1 h0
    rw [show Q n = _ from rfl, hsm]
    simp only [Pi.smul_apply, hsub, Pi.sub_apply, h1, h0]
  filter_upwards [hae, ae_all_iff.mpr he] with sample hw hsample
  have hpath := (tendsto_path_differenceQuotient (hX sample).hasDerivAt).comp hs.tendsto_atTop
  have heq : (fun k => Q (s k) sample) = fun k =>
      (differenceStep (s k))⁻¹ • (X (u + differenceStep (s k)) sample - X u sample) :=
    funext (fun k => hsample (s k))
  change Tendsto (fun k => Q (s k) sample) atTop (𝓝 (d sample)) at hw
  rw [heq] at hw
  exact tendsto_nhds_unique hw hpath

theorem gaussianRegularProcess_contDiff_infty (sample : ℕ → ℝ) :
    ContDiff ℝ ∞ (fun u => gaussianRegularProcess u sample) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  exact (gaussianRegularProcess_analytic sample u (mem_univ u)).contDiffAt

theorem gaussianSechHigherJetL2_ae_path (r : ℕ) {u : ℝ} (hu : 0 < u) :
    gaussianSechHigherJetL2 r u =ᵐ[gaussianCoefficientMeasure]
      fun sample => iteratedDeriv r (fun t => gaussianRegularProcess t sample) u := by
  induction r generalizing u with
  | zero => simpa only [gaussianSechHigherJetL2, iteratedDeriv_zero] using gaussianSechL2_ae_regular u
  | succ r ih =>
    have hDiff (sample : ℕ → ℝ) : Differentiable ℝ
        (iteratedDeriv r (fun t => gaussianRegularProcess t sample)) :=
      (gaussianRegularProcess_contDiff_infty sample).differentiable_iteratedDeriv r
        (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top r))
    have hh := l2_derivative_ae_of_right_path_derivative (gaussianSechHigherJetL2 r)
      (fun t sample => iteratedDeriv r (fun x => gaussianRegularProcess x sample) t) u
      (gaussianSechHigherJetL2 (r + 1) u) (hasDerivAt_gaussianSechHigherJetL2 r hu)
      (fun sample => hDiff sample u) (fun t ht => ih (hu.trans_le ht))
    simpa only [iteratedDeriv_succ] using hh

theorem measurable_gaussianRegularHigherJet_joint (r : ℕ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) => iteratedDeriv r (fun u => gaussianRegularProcess u p.2) p.1) := by
  induction r with
  | zero => simpa only [iteratedDeriv_zero] using measurable_gaussianRegularProcess_joint
  | succ r ih =>
    simpa only [iteratedDeriv_succ] using
      measurable_path_deriv_joint (fun t sample => iteratedDeriv r (fun u => gaussianRegularProcess u sample) t) ih
        (fun sample => (gaussianRegularProcess_contDiff_infty sample).differentiable_iteratedDeriv r
          (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top r)))

end KacSecondMomentLimitSet
