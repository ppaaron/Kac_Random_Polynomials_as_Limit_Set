import KacLimitSet2611.PathDerivative

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem l2_derivative_ae_of_ae_path_derivative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℝ → Lp ℝ 2 μ) (X : ℝ → Ω → ℝ) (u : ℝ) (d : Lp ℝ 2 μ)
    (hY : HasDerivAt Y d u) (hX : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun t => X t ω) u)
    (h : ∀ t, Y t =ᵐ[μ] X t) :
    d =ᵐ[μ] fun ω => deriv (fun t => X t ω) u := by
  let Q (n : ℕ) := (differenceStep n)⁻¹ • (Y (u + differenceStep n) - Y u)
  have hQ : Tendsto Q atTop (𝓝 d) := tendsto_path_differenceQuotient hY
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have he (n : ℕ) : Q n =ᵐ[μ] fun ω =>
      (differenceStep n)⁻¹ • (X (u + differenceStep n) ω - X u ω) := by
    filter_upwards [Lp.coeFn_smul ((differenceStep n)⁻¹) (Y (u + differenceStep n) - Y u),
      Lp.coeFn_sub (Y (u + differenceStep n)) (Y u), h (u + differenceStep n), h u]
      with ω hsm hsub h1 h0
    rw [show Q n = _ from rfl, hsm]
    simp only [Pi.smul_apply, hsub, Pi.sub_apply, h1, h0]
  filter_upwards [hae, ae_all_iff.mpr he, hX] with ω hw hω hDiff
  have hpath := (tendsto_path_differenceQuotient hDiff.hasDerivAt).comp hs.tendsto_atTop
  have heq : (fun k => Q (s k) ω) = fun k =>
      (differenceStep (s k))⁻¹ • (X (u + differenceStep (s k)) ω - X u ω) :=
    funext (fun k => hω (s k))
  change Tendsto (fun k => Q (s k) ω) atTop (𝓝 (d ω)) at hw
  rw [heq] at hw
  exact tendsto_nhds_unique hw hpath

end KacFiniteMomentLimitSet
