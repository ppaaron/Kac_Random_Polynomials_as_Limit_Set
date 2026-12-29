import KacFiniteMomentLimitSet.FilledPairLaw
import KacFiniteMomentLimitSet.PowerMomentTruncation
import KacFiniteMomentLimitSet.BoundedLocalMGF

set_option autoImplicit false

/-! Actual centered residuals of the filling construction in (B.61).
Their small variance uses the joint pair law, rather than the two marginals. -/

open MeasureTheory ProbabilityTheory Set

namespace KacFiniteMomentLimitSet

noncomputable def filledResidual (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  (truncationSet b).indicator (fun x => x) z.1 - z.2

theorem filledResidual_measurable (b : ℝ) : Measurable (filledResidual b) :=
  ((measurable_id.indicator (truncationSet_measurable b)).comp measurable_fst).sub measurable_snd

theorem filledPairLaw_ae_support {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) :
    ∀ᵐ z ∂filledPairLaw ν B, |z.2| ≤ B ∧ (|z.1| ≤ B → z.1 = z.2) := by
  letI := smallCoefficientLaw_probability hMass
  have hSet : MeasurableSet {z : ℝ × ℝ | |z.2| ≤ B ∧ (|z.1| ≤ B → z.1 = z.2)} := by
    measurability
  apply (ae_map_iff (fillingPairMap_measurable B).aemeasurable hSet).mpr
  have hSmall : ∀ᵐ z : ℝ × ℝ ∂ν.prod (smallCoefficientLaw ν B), |z.2| ≤ B :=
    measurePreserving_snd.quasiMeasurePreserving.ae (smallCoefficientLaw_ae_bounded ν B)
  filter_upwards [hSmall] with z hz
  by_cases hx : z.1 ∈ truncationSet B
  · simpa [fillingPairMap, conditionalReconstruct, hx] using hz
  · have hx' : ¬ |z.1| ≤ B := hx
    simpa [fillingPairMap, conditionalReconstruct, hx, hx'] using hz

theorem filledResidual_pointwise_bounds {B b : ℝ} (hB : 0 ≤ B) (hBb : B ≤ b)
    {z : ℝ × ℝ} (hz : |z.2| ≤ B ∧ (|z.1| ≤ B → z.1 = z.2)) :
    |filledResidual b z| ≤ 2 * b ∧
      (filledResidual b z) ^ 2 ≤ 4 * ({x : ℝ | B < |x|}.indicator (fun x => x ^ 2) z.1) := by
  have hTrunc : |(truncationSet b).indicator (fun x : ℝ => x) z.1| ≤ b := by
    by_cases hx : z.1 ∈ truncationSet b
    · simpa only [Set.indicator_of_mem hx] using hx
    · simp only [Set.indicator_of_notMem hx, abs_zero]
      exact hB.trans hBb
  have hFirst : |filledResidual b z| ≤ 2 * b := by
    unfold filledResidual
    have h := abs_sub ((truncationSet b).indicator (fun x : ℝ => x) z.1) z.2
    linarith only [h, hTrunc, hz.1, hBb]
  refine ⟨hFirst, ?_⟩
  by_cases hx : |z.1| ≤ B
  · have hxb : z.1 ∈ truncationSet b := hx.trans hBb
    have hZero : filledResidual b z = 0 := by
      rw [filledResidual, Set.indicator_of_mem hxb, hz.2 hx, sub_self]
    have hLarge : z.1 ∉ {x : ℝ | B < |x|} := not_lt.mpr hx
    rw [hZero, Set.indicator_of_notMem hLarge]
    norm_num
  · have hLarge : z.1 ∈ {x : ℝ | B < |x|} := lt_of_not_ge hx
    have hLarge' : B < |z.1| := hLarge
    have hTrunc' : |(truncationSet b).indicator (fun x : ℝ => x) z.1| ≤ |z.1| := by
      by_cases hxb : z.1 ∈ truncationSet b <;> simp [hxb]
    have hBound : |filledResidual b z| ≤ 2 * |z.1| := by
      have h := abs_sub ((truncationSet b).indicator (fun x : ℝ => x) z.1) z.2
      unfold filledResidual
      linarith only [h, hTrunc', hz.1, hLarge'.le]
    rw [Set.indicator_of_mem hLarge]
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hBound 2
    norm_num only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hSq
    exact hSq

theorem filledResidual_memLp {ν : Measure ℝ} [IsProbabilityMeasure ν] {B b : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 ≤ B) (hBb : B ≤ b) :
    MemLp (filledResidual b) 2 (filledPairLaw ν B) := by
  letI := filledPairLaw_probability hMass
  apply MemLp.of_bound (filledResidual_measurable b).aestronglyMeasurable (2 * b)
  filter_upwards [filledPairLaw_ae_support hMass] with z hz
  simpa only [Real.norm_eq_abs] using (filledResidual_pointwise_bounds hB hBb hz).1

theorem filledResidual_second_moment {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B b : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B) (hBb : B ≤ b)
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    (∫ z, filledResidual b z ^ 2 ∂filledPairLaw ν B) ≤
      4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  letI := filledPairLaw_probability hMass
  let E := {x : ℝ | B < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hSq : Integrable (fun x : ℝ => x ^ 2) ν := by
    simpa only [Real.rpow_two, sq_abs] using KacLimitSet2611.integrable_abs_rpow_of_le
      measurable_id (by norm_num : (0 : ℝ) < 2) hp hM
  have hFst : MeasurePreserving Prod.fst (filledPairLaw ν B) ν := ⟨measurable_fst, filledPairLaw_first hMass⟩
  have hFstLaw : HasLaw Prod.fst ν (filledPairLaw ν B) := ⟨measurable_fst.aemeasurable, hFst.map_eq⟩
  have hPull := hFstLaw.integral_comp (hSq.indicator hE).aestronglyMeasurable
  simp only [Function.comp_apply] at hPull
  have hTail := hFst.integrable_comp_of_integrable (hSq.indicator hE)
  have hR := (filledResidual_memLp hMass hB.le hBb).integrable_sq
  have hPoint : ∀ᵐ z ∂filledPairLaw ν B,
      filledResidual b z ^ 2 ≤ 4 * E.indicator (fun x => x ^ 2) z.1 := by
    filter_upwards [filledPairLaw_ae_support hMass] with z hz
    exact (filledResidual_pointwise_bounds hB.le hBb hz).2
  calc
    _ ≤ ∫ z, 4 * E.indicator (fun x => x ^ 2) z.1 ∂filledPairLaw ν B :=
      integral_mono_ae hR (hTail.const_mul 4) hPoint
    _ = 4 * ∫ x : ℝ in E, x ^ 2 ∂ν := by
      rw [integral_const_mul, hPull,
        integral_indicator hE]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (integral_second_tail_le hB hp hM) (show (0 : ℝ) ≤ 4 by norm_num)
      nlinarith only [h]

theorem filledResidual_centered_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν] {p B b : ℝ}
    (hMass : ν (truncationSet B) ≠ 0) (hB : 0 < B) (hBb : B ≤ b)
    (hp : 2 ≤ p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    let R := filledPairLaw ν B
    let m := ∫ z, filledResidual b z ∂ R
    (∀ᵐ z ∂ R, |filledResidual b z - m| ≤ 4 * b) ∧
      (∫ z, filledResidual b z - m ∂ R) = 0 ∧
      (∫ z, (filledResidual b z - m) ^ 2 ∂ R) ≤
        4 * B ^ (2 - p) * (∫ x : ℝ, |x| ^ p ∂ν) := by
  dsimp only
  let R := filledPairLaw ν B
  let m := ∫ z, filledResidual b z ∂ R
  letI := filledPairLaw_probability hMass
  have hL := filledResidual_memLp hMass hB.le hBb
  have hI := hL.integrable (by norm_num)
  have hBound : ∀ᵐ z ∂ R, |filledResidual b z| ≤ 2 * b := by
    filter_upwards [filledPairLaw_ae_support hMass] with z hz
    exact (filledResidual_pointwise_bounds hB.le hBb hz).1
  have hMean : |m| ≤ 2 * b := by
    calc
      _ ≤ ∫ z, |filledResidual b z| ∂ R := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := R) (filledResidual b)
      _ ≤ ∫ _z : ℝ × ℝ, 2 * b ∂ R := integral_mono_ae hI.abs (integrable_const _) hBound
      _ = 2 * b := by rw [integral_const]; simp
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hBound] with z hz
    exact (abs_sub _ _).trans (by linarith only [hz, hMean])
  · rw [integral_sub hI (integrable_const _), integral_const]
    simp
  · rw [← variance_eq_integral (filledResidual_measurable b).aemeasurable, variance_eq_sub hL]
    exact (sub_le_self _ (sq_nonneg _)).trans (filledResidual_second_moment hMass hB hBb hp hM)

end KacFiniteMomentLimitSet
