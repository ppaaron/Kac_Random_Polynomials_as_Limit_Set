import KacChapterSeven.OutwardTailTest

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem positivePart_mean (a : ℝ) : (∫ x : ℝ, x ∂positivePart a) = 1/2 := by
  rw [positivePart, integral_smul_measure, positivePart_constant, smul_eq_mul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (Real.exp_pos _).le,
    integral_id]
  have := Real.exp_pos a
  norm_num
  field_simp

theorem positivePart_cap {f : ℝ → ℝ} {a : ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ a) : (∫ x, f x ∂positivePart a) ≤ a / Real.exp a := by
  have hi : Integrable f (volume.restrict (Ioo 0 (Real.exp a))) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
  rw [positivePart, integral_smul_measure, positivePart_constant, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (integral_mono hi (integrable_const a)
    (fun x => (le_abs_self _).trans (hb x))) (by positivity : 0 ≤ (Real.exp a ^ 2)⁻¹)).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioo, sub_zero, max_eq_left (Real.exp_pos _).le,smul_eq_mul]
  exact le_of_eq (by field_simp)

def truncMean (k : ℕ) := ∫ y, trim (scale k) y ∂outwardY

theorem outward_drift :
    ∀ᶠ k in atTop, truncMean k - shift ≤ -(normalizer / 8) / scale k := by
  have hD := sub_pos.mpr decay_range.2
  let D := 6 * (1-decay)⁻¹
  have hD' : 0 < D := by unfold D; positivity
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop 16000),
    scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 1).eventually
    (eventually_ge_atTop (4+8*D)))] with k hk he
  let a := scale k
  have ha : 0 < a := by unfold a; linarith
  have hh := height_pos k
  simp only [pow_one] at he
  change 4+8*D ≤ height k / a at he
  have he' := (le_div_iff₀ ha).mp he
  have hq : a / height k ≤ 1/4 := by
    rw [div_le_iff₀ hh]; nlinarith only [he',mul_pos hD' ha]
  have hd : D / height k ≤ (1/8) / a := by
    rw [div_le_div_iff₀ hh ha]; nlinarith only [he',ha]
  let f := fun x => x - trim a x
  have hm : Measurable f := measurable_id.sub (trim_meas _)
  have hz (x : ℝ) (hx : |x| ≤ a) : f x = 0 := by simp [f,trim,hx]
  have hb (x : ℝ) : |f x| ≤ weight x := by
    unfold f trim weight
    split <;> simp
    positivity
  have hi := (positive_weight_integrable a).mono' (f := fun x => x)
    measurable_id.aestronglyMeasurable (ae_of_all _ (fun x => by simp [weight]))
  have ht := hi.mono (f := trim a) (trim_meas _).aestronglyMeasurable
    (ae_of_all _ (fun x => by unfold trim; split <;> simp))
  have hm' : 1/4 ≤ ∫ x, f x ∂positivePart a := by
    unfold f
    rw [integral_sub hi ht,positivePart_mean]
    linarith only [(positivePart_cap (trim_meas a) (trim_bound ha.le)).trans hq]
  have hr : (1/8) / a ≤ ∫ x, f x ∂rawOutward := by
    have h := (abs_le.mp (raw_tail_test hk hm hz hb)).1
    change -(D / height k) ≤ _ - _ / a at h
    have hu := div_le_div_of_nonneg_right hm' ha.le
    unfold a at *
    simp only [div_eq_mul_inv] at hd h hu ⊢
    linarith only [h,hd,hu]
  have ht' : Integrable (trim a) outwardY :=
    outwardY_first.mono (trim_meas _).aestronglyMeasurable
      (ae_of_all _ (fun x => by unfold trim; split <;> simp))
  have hs : shift - truncMean k = normalizer * (∫ x, f x ∂rawOutward) := by
    unfold shift truncMean
    rw [← integral_sub outwardY_first ht',outwardY,integral_smul_measure,smul_eq_mul]
    rfl
  have hx := mul_le_mul_of_nonneg_left hr normalizer_pos.le
  change truncMean k - shift ≤ -(normalizer / 8) / a
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx,hs]

end KacChapterSeven
