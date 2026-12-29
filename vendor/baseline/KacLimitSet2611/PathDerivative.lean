import KacLimitSet2611.L2RandomMoments

/-! Measurable path derivatives and identification with an L² derivative. -/

open MeasureTheory Set Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def differenceStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem differenceStep_pos (n : ℕ) : 0 < differenceStep n := by
  unfold differenceStep
  positivity

theorem tendsto_differenceStep_punctured :
    Tendsto differenceStep atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall
    (fun n => (differenceStep_pos n).ne')⟩

theorem tendsto_path_differenceQuotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {u : ℝ} {d : E} (h : HasDerivAt f d u) :
    Tendsto (fun n => (differenceStep n)⁻¹ • (f (u + differenceStep n) - f u))
      atTop (𝓝 d) :=
  h.tendsto_slope_zero.comp tendsto_differenceStep_punctured

theorem measurable_path_deriv_joint {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (hm : Measurable (fun p : ℝ × Ω => X p.1 p.2))
    (hd : ∀ ω, Differentiable ℝ (fun u => X u ω)) :
    Measurable (fun p : ℝ × Ω => deriv (fun u => X u p.2) p.1) := by
  let Q (n : ℕ) (p : ℝ × Ω) := (differenceStep n)⁻¹ *
    (X (p.1 + differenceStep n) p.2 - X p.1 p.2)
  have hQ (n : ℕ) : Measurable (Q n) := by
    have hShift : Measurable (fun p : ℝ × Ω => (p.1 + differenceStep n,p.2)) :=
      (measurable_fst.add measurable_const).prodMk measurable_snd
    have hShiftX : Measurable (fun p : ℝ × Ω => X (p.1 + differenceStep n) p.2) :=
      Measurable.comp (g := fun p : ℝ × Ω => X p.1 p.2)
        (f := fun p : ℝ × Ω => (p.1 + differenceStep n,p.2)) hm hShift
    exact measurable_const.mul (hShiftX.sub hm)
  apply measurable_of_tendsto_metrizable hQ
  apply tendsto_pi_nhds.mpr
  intro p
  simpa only [Q, smul_eq_mul] using
    tendsto_path_differenceQuotient (hd p.2 p.1).hasDerivAt

theorem l2_derivative_ae_of_path_derivative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℝ → Lp ℝ 2 μ) (X : ℝ → Ω → ℝ) (u : ℝ) (d : Lp ℝ 2 μ)
    (hY : HasDerivAt Y d u) (hX : ∀ ω, DifferentiableAt ℝ (fun t => X t ω) u)
    (h : ∀ t, Y t =ᵐ[μ] X t) :
    d =ᵐ[μ] fun ω => deriv (fun t => X t ω) u := by
  let Q (n : ℕ) := (differenceStep n)⁻¹ • (Y (u + differenceStep n) - Y u)
  have hQ : Tendsto Q atTop (𝓝 d) := tendsto_path_differenceQuotient hY
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have he (n : ℕ) : Q n =ᵐ[μ] fun ω =>
      (differenceStep n)⁻¹ • (X (u + differenceStep n) ω - X u ω) := by
    filter_upwards [
      Lp.coeFn_smul ((differenceStep n)⁻¹) (Y (u + differenceStep n) - Y u),
      Lp.coeFn_sub (Y (u + differenceStep n)) (Y u), h (u + differenceStep n), h u]
      with ω hsm hsub h1 h0
    rw [show Q n = _ from rfl, hsm]
    simp only [Pi.smul_apply, hsub, Pi.sub_apply, h1, h0]
  filter_upwards [hae, ae_all_iff.mpr he] with ω hw hω
  have hpath := (tendsto_path_differenceQuotient (hX ω).hasDerivAt).comp hs.tendsto_atTop
  have heq : (fun k => Q (s k) ω) = fun k =>
      (differenceStep (s k))⁻¹ • (X (u + differenceStep (s k)) ω - X u ω) :=
    funext (fun k => hω (s k))
  change Tendsto (fun k => Q (s k) ω) atTop (𝓝 (d ω)) at hw
  rw [heq] at hw
  exact tendsto_nhds_unique hw hpath

end KacLimitSet2611
