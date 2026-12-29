import KacChapterSeven.IntervalBound
import KacFiniteMomentLimitSet.UniformCappedCoefficientLaws
import KacFiniteMomentLimitSet.UniformCappedSmallSupport
import KacSecondMomentLimitSet.SecondMomentBasics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacFiniteMomentLimitSet KacSecondMomentLimitSet

def StageAtMost (A : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ h L s, SparseParameters h L ∧ Vstage h s ≤ A ∧ ν = unitLaw h L s

theorem stage_moments {A : ℝ} {ν : Measure ℝ} (hν : StageAtMost A ν) :
    FiniteSecondMoment ν ∧ (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x^2 ∂ν) = 1 := by
  obtain ⟨h,L,s,hp,_,rfl⟩ := hν
  exact unit_standard hp s

theorem stage_near_zero {A c : ℝ} (ha : 0 < A) (hc : 0 < c) :
    ∃ a > 0, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost A ν →
      ν.real {x | x ≠ 0 ∧ |x| < a} ≤ c := by
  let a := c / (2 * √A)
  have ht : 0 < a := by unfold a; positivity
  refine ⟨a,ht,?_⟩
  rintro ν _ ⟨h,L,s,hp,hv,rfl⟩
  letI := product_probability hp
  have hm : MeasurableSet {x : ℝ | x ≠ 0 ∧ |x| < a} :=
    (measurableSet_singleton (0:ℝ)).compl.inter (measurableSet_lt measurable_id.abs measurable_const)
  apply ENNReal.toReal_le_of_le_ofReal hc.le
  unfold unitLaw
  rw [Measure.map_apply (measurable_unit h s) hm]
  change ((gaussianReal 0 1).prod (sparseProduct h L)) _ ≤ _
  rw [Measure.prod_apply_symm (hm.preimage (measurable_unit h s))]
  apply le_trans (b := ∫⁻ _ : Path, ENNReal.ofReal c ∂sparseProduct h L)
  · apply lintegral_mono
    intro y
    let r := partialLayers s y
    let d := √(Vstage h s)
    have hd : 0 < d := Real.sqrt_pos.mpr (zero_lt_one.trans_le (Vstage_lower hp s))
    let B := Icc (-a*d-r) (a*d-r)
    apply le_trans (b := gaussianReal 0 1 B)
    · apply measure_mono
      intro x hx
      have he : |(x+r)/d| < a := hx.2
      obtain ⟨h₁,h₂⟩ := abs_lt.mp he
      constructor <;> linarith only [(lt_div_iff₀ hd).mp h₁,(div_lt_iff₀ hd).mp h₂]
    · rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
      apply ENNReal.ofReal_le_ofReal
      have hi : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict B) := integrable_const _
      refine (integral_mono (integrable_gaussianPDFReal 0 1).integrableOn hi normal_pdf_bound).trans ?_
      unfold B
      rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc]
      have he : a*(2*√A) = c := div_mul_cancel₀ _ (by positivity)
      exact max_le (by linarith only [he,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) ht.le,
        show d = √(Vstage h s) from rfl]) hc.le
  · simp

theorem stage_capped_gap {A : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : StageAtMost A ν) {B : ℝ} (hB : 2 ≤ B) :
    1/2 ≤ ν.real (truncationSet B) ∧
    ∀ z : ℝ, (smallCoefficientLaw ν B).real (Icc (z - intervalRadius A) (z + intervalRadius A)) ≤
      1 - 1/4 := by
  obtain ⟨h2,_,h1⟩ := stage_moments hν
  have hp : 0 < B := by linarith
  have ht := measure_abs_gt_le_power_moment (by norm_num : (0:ℝ) < 2)
    hp (finite_second_moment_abs_rpow_two h2)
  simp only [Real.rpow_two,sq_abs,h1] at ht
  have hsum := probReal_add_probReal_compl (μ := ν) (truncationSet_measurable B)
  rw [show (truncationSet B)ᶜ = {x : ℝ | B < |x|} by ext x; simp [truncationSet]] at hsum
  have hh : 1 - (1:ℝ)/2/2 ≤ ν.real (truncationSet B) := by
    have hb : (1:ℝ)/B^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith only [hsum,ht,hb]
  refine ⟨by linarith only [hh], ?_⟩
  obtain ⟨h,L,s,hp',hv,rfl⟩ := hν
  simpa only [show (1:ℝ)/2/2 = 1/4 by norm_num] using smallCoefficientLaw_interval_gap
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (unit_interval_gap hp' hv) hh

end KacChapterSeven
