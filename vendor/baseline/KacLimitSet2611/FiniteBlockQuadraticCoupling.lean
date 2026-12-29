import KacLimitSet2611.StandardizedQuantileQuadratic
import KacLimitSet2611.FiniteProductBlockSum
import KacLimitSet2611.GaussianConsProduct
import KacLimitSet2611.CouplingViaConditionalLaw

/-! Couple the full finite vectors using the common quantiles of their total
sums, with a polynomial rate in mean square of the normalized total error. -/
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory

namespace KacLimitSet2611

theorem exists_iid_gaussian_block_quadratic_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν)
    (hmean : (∫ x : ℝ,x ∂ν)=0) (hsq : (∫ x : ℝ,x^2 ∂ν)=1) :
    ∃ C > (0:ℝ), ∀ d > (0:ℕ),
      ∃ P : Measure ((Fin d → ℝ) × (Fin d → ℝ)), IsProbabilityMeasure P ∧
        P.map Prod.fst = Measure.infinitePi (fun _ : Fin d => ν) ∧
        P.map Prod.snd = standardGaussianFinProduct d ∧
        (∫ p, (normalizedFiniteBlockSum p.1-normalizedFiniteBlockSum p.2)^2 ∂P)
          ≤ C*(d:ℝ)^(-1/128:ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_standardized_quantile_quadratic_rate hExp hmean hsq
  refine ⟨C,hC,?_⟩
  intro d hd
  let A := Fin d → ℝ
  let T : A → ℝ := normalizedFiniteBlockSum
  let μ := Measure.infinitePi (fun _ : Fin d => ν)
  let Q := cdfQuantile (normalizedConvolutionLaw ν d)
  let H := cdfQuantile (gaussianReal 0 1)
  have hQ : Measurable Q := measurable_cdfQuantile _
  have hH : Measurable H := measurable_cdfQuantile _
  have hT : Measurable T := measurable_normalizedFiniteBlockSum d
  have hLaw : openUnitUniform.map Q = μ.map T :=
    (map_cdfQuantile_openUnitUniform _).trans (map_normalizedFiniteBlockSum ν d).symm
  obtain ⟨m,hm,hM₁,hM₂,hae⟩ := exists_sample_with_statistic openUnitUniform μ hQ hT hLaw
  letI : IsProbabilityMeasure m := hm
  let R := m.prod (standardGaussianFinProduct d)
  let X (p : (ℝ × A) × A) := p.1.2
  let Z (q : ℝ × A) := H q.1
  let W (p : (ℝ × A) × A) : Fin (d+1) → ℝ := Fin.cons (Z p.1) p.2
  let Y (p : (ℝ × A) × A) : A := finiteGaussianMeanBridge (W p)
  have hfst : MeasurePreserving (Prod.fst : ℝ × A → ℝ) m openUnitUniform :=
    ⟨measurable_fst,hM₁⟩
  have hZ : MeasurePreserving Z m (gaussianReal 0 1) :=
    (show MeasurePreserving H openUnitUniform (gaussianReal 0 1) from
      ⟨hH,map_cdfQuantile_openUnitUniform _⟩).comp hfst
  have hW : MeasurePreserving W R (standardGaussianFinProduct (d+1)) :=
    (measurePreserving_gaussianCons d).comp (hZ.prod (MeasurePreserving.id _))
  have hY : MeasurePreserving Y R (standardGaussianFinProduct d) :=
    (show MeasurePreserving finiteGaussianMeanBridge (standardGaussianFinProduct (d+1))
      (standardGaussianFinProduct d) from
        ⟨measurable_finiteGaussianMeanBridge d,map_finiteGaussianMeanBridge hd⟩).comp hW
  have hX : MeasurePreserving X R μ :=
    (show MeasurePreserving (Prod.snd : ℝ × A → A) m μ from
      ⟨measurable_snd,hM₂⟩).comp measurePreserving_fst
  let F (p : (ℝ × A) × A) := (X p,Y p)
  have hF : Measurable F := hX.measurable.prodMk hY.measurable
  let P := R.map F
  refine ⟨P,Measure.isProbabilityMeasure_map hF.aemeasurable,?_,?_,?_⟩
  · change (R.map F).map Prod.fst=μ
    rw [Measure.map_map measurable_fst hF]
    exact hX.map_eq
  · change (R.map F).map Prod.snd=standardGaussianFinProduct d
    rw [Measure.map_map measurable_snd hF]
    exact hY.map_eq
  · have hU : MeasurePreserving (fun p : (ℝ × A) × A => p.1.1) R openUnitUniform :=
      hfst.comp measurePreserving_fst
    have h1 (p : (ℝ × A) × A) : T (Y p)=H p.1.1 := by
      change (∑ j,finiteGaussianMeanBridge (W p) j)/Real.sqrt (d:ℝ) = H p.1.1
      rw [sum_finiteGaussianMeanBridge hd,show W p 0 = H p.1.1 from rfl]
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    have h2 : ∀ᵐ p ∂ R, T (X p)=Q p.1.1 :=
      ((show MeasurePreserving Prod.fst R m from measurePreserving_fst).quasiMeasurePreserving.ae hae).mono
        (fun _ hh => hh.symm)
    have hProbe : Measurable (fun p : A × A => (T p.1-T p.2)^2) :=
      ((hT.comp measurable_fst).sub (hT.comp measurable_snd)).pow_const 2
    have hUProbe : Measurable (fun u => (Q u-H u)^2) := (hQ.sub hH).pow_const 2
    change (∫ p : A × A,(T p.1-T p.2)^2 ∂ (R.map F)) ≤ _
    rw [integral_map hF.aemeasurable hProbe.aestronglyMeasurable]
    calc
      _ = ∫ p,(Q p.1.1-H p.1.1)^2 ∂ R := by
        apply integral_congr_ae
        filter_upwards [h2] with p hp
        simp only [F,hp,h1]
      _ = ∫ u,(Q u-H u)^2 ∂openUnitUniform := by
        have he := integral_map (μ:=R) hU.measurable.aemeasurable hUProbe.aestronglyMeasurable
        rw [hU.map_eq] at he
        exact he.symm
      _ ≤ _ := h d hd

end KacLimitSet2611

