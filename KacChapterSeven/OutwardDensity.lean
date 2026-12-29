import KacChapterSeven.OutwardOneRoot
import KacChapterSeven.InwardDensity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem kernel_lower {x t q : ℝ} (hx : |x| ≤ t) (hq : 0 ≤ q)
    (hc : q^3*(1+t)^4 ≤ 1) : q ≤ (1+|x|)^(-(1+alpha)) := by
  have ht := (abs_nonneg x).trans hx
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+|x|)
    (by norm_num [alpha] : -(4/3:ℝ) ≤ -(1+alpha)))
  rw [Real.rpow_neg (by positivity),← one_div,le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),one_pow,
    show (4/3:ℝ)*(3:ℕ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hx 1) _) (by positivity)).trans hc

theorem symmetric_mass_lower {a : ℝ} (ha : 2 ≤ a) :
    ENNReal.ofReal (1 + 1/8) ≤ symmetricPart a univ := by
  let f := fun x : ℝ => ENNReal.ofReal ((1+|x|)^(-(1+alpha)))
  let S := Icc (-2:ℝ) 2
  let T := Icc (-1:ℝ) 1
  let g := T.indicator (fun _ => ENNReal.ofReal (1/6))
  have hs : S ⊆ Icc (-a) a := Icc_subset_Icc (by linarith) ha
  have ht : T ⊆ S := Icc_subset_Icc (by norm_num) (by norm_num)
  rw [symmetricPart,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply le_trans _ (lintegral_mono' (Measure.restrict_mono hs le_rfl) (le_refl f))
  have h : ∀ᵐ x ∂volume.restrict S, ENNReal.ofReal (1/5) + g x ≤ f x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with x hx
    unfold g f
    by_cases hh : x ∈ T
    · rw [indicator_of_mem hh,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (kernel_lower (abs_le.mpr hh) (by norm_num) (by norm_num))
    · rw [indicator_of_notMem hh,add_zero]
      exact ENNReal.ofReal_le_ofReal (kernel_lower (abs_le.mpr hx) (by norm_num) (by norm_num))
  apply le_trans _ (lintegral_mono_ae h)
  unfold g
  rw [lintegral_add_left measurable_const,lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict_of_subset ht,lintegral_const,lintegral_const,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

theorem layer_dominated (k : ℕ) (B : Set ℝ) : outwardLayer k B ≤ outwardLayer k univ * volume B := by
  let a := scale k
  have ha : 2 ≤ a := by
    change scale 0 ≤ scale k
    exact scale_strict.monotone (Nat.zero_le _)
  have he : Real.exp (-2*a) ≤ 1/8 := by
    rw [neg_mul,Real.exp_neg,← one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    apply le_trans _ (Real.exp_le_exp.mpr (by norm_num; linarith : (4:ℕ) * (1:ℝ) ≤ 2*a))
    rw [Real.exp_nat_mul]
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hu : symmetricPart a B ≤ volume B := (symPart_le a B).trans (Measure.restrict_le_self B)
  have hv : positivePart a B ≤ ENNReal.ofReal (1/8) * volume B := by
    rw [positivePart,Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal he) (Measure.restrict_le_self B)
  rw [outwardLayer,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,
    Measure.add_apply,Measure.add_apply]
  apply mul_le_mul_right
  apply (add_le_add hu hv).trans
  rw [← one_mul (volume B),← mul_assoc,mul_one,← add_mul,one_mul]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact (symmetric_mass_lower ha).trans le_self_add

theorem outward_density : IntervalDensity outwardLaw := by
  letI := raw_finite
  intro a b _
  rw [outwardLaw,Measure.map_apply (by fun_prop) measurableSet_Icc]
  change outwardY ((fun y => y - shift) ⁻¹' Icc a b) ≤ _
  rw [show (fun y => y - shift) ⁻¹' Icc a b = Icc (a+shift) (b+shift) by
    ext x; simp]
  let B := Icc (a+shift) (b+shift)
  have h : rawOutward B ≤ rawOutward univ * volume B := by
    rw [rawOutward,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable,
      ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum (fun k => layer_dominated k _)
  rw [outwardY,Measure.smul_apply,smul_eq_mul]
  apply (mul_le_mul_right h (rawOutward univ)⁻¹).trans
  rw [← mul_assoc,ENNReal.inv_mul_cancel raw_mass_pos.ne' (measure_ne_top _ _),one_mul,
    Real.volume_Icc,add_sub_add_right_eq_sub]

end KacChapterSeven
