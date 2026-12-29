import KacFiniteMomentLimitSet.FilledResidualMoments
import KacFiniteMomentLimitSet.MeanCancellation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KacFiniteMomentLimitSet

theorem filledResidual_mean_formula {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B b : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) (hp : 1 ≤ p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) :
    (∫ z, filledResidual b z ∂filledPairLaw ν B) =
      -(∫ x : ℝ in {x | b < |x|}, x ∂ν) - truncationMean ν B := by
  have hAbs : Integrable (fun x : ℝ => |x|) ν := by
    simpa only [Real.rpow_one] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 1) hp hM
  have hId : Integrable (fun x : ℝ => x) ν :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using hAbs)
  have hSmall := smallCoefficientLaw_integrable hMass hId
  have hFst : MeasurePreserving Prod.fst (filledPairLaw ν B) ν := ⟨measurable_fst, filledPairLaw_first hMass⟩
  have hSnd : MeasurePreserving Prod.snd (filledPairLaw ν B) (smallCoefficientLaw ν B) :=
    ⟨measurable_snd, filledPairLaw_second hMass⟩
  have hTrunc := hId.indicator (truncationSet_measurable b)
  have hI := hFst.integrable_comp_of_integrable hTrunc
  have hJ := hSnd.integrable_comp_of_integrable hSmall
  have hSub := integral_sub hI hJ
  simp only [Function.comp_apply] at hSub
  have hFstLaw : HasLaw Prod.fst ν (filledPairLaw ν B) := ⟨hFst.aemeasurable, hFst.map_eq⟩
  have hSndLaw : HasLaw Prod.snd (smallCoefficientLaw ν B) (filledPairLaw ν B) := ⟨hSnd.aemeasurable, hSnd.map_eq⟩
  have hFirst := hFstLaw.integral_comp hTrunc.aestronglyMeasurable
  have hSecond := hSndLaw.integral_comp hSmall.aestronglyMeasurable
  simp only [Function.comp_apply] at hFirst hSecond
  change (∫ z, (truncationSet b).indicator (fun x => x) z.1 - z.2 ∂filledPairLaw ν B) = _
  rw [hSub, hFirst, hSecond, integral_indicator (truncationSet_measurable b)]
  rw [truncationSet, truncated_raw_mean_eq_neg_tail hp hM hMean]
  rfl

theorem filledResidual_centered_local_mgf {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B b t : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B) (hBb : B ≤ b)
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hScale : |t| * (4 * b) ≤ 1) :
    let R := filledPairLaw ν B
    let m := ∫ z, filledResidual b z ∂ R
    Integrable (fun z => Real.exp (t * (filledResidual b z - m))) R ∧
      mgf (fun z => filledResidual b z - m) R t ≤
        Real.exp (Real.exp 1 * (4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν)) * t ^ 2) := by
  dsimp only
  letI := filledPairLaw_probability hMass
  have hL := (filledResidual_memLp hMass hB.le hBb).sub (memLp_const (∫ z, filledResidual b z ∂filledPairLaw ν B))
  obtain ⟨hBound, hMean, hSecond⟩ := filledResidual_centered_bounds hMass hB hBb hp hM
  exact bounded_centered_local_mgf ((filledResidual_measurable b).sub_const _) hL hBound hMean hSecond hScale

end KacFiniteMomentLimitSet
