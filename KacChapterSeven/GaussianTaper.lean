import KacChapterSeven.TaperedTransfer
import KacLimitSet2611.GaussianFiniteForm
import KacSecondMomentLimitSet.PrefixMaximalSubgaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem standard_interval_density : IntervalDensity (gaussianReal 0 1) := by
  intro a b hab
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc a b)) := integrable_const _
  refine (integral_mono (integrable_gaussianPDFReal 0 1).integrableOn hi normal_pdf_bound).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]

theorem standard_interval_form {N : ℕ} (a : Fin N → ℝ) {t b : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hv : b^2 ≤ ∑ i, a i ^ 2) :
    gaussianCoefficientMeasure.real {g | |gaussianFiniteForm a g| ≤ t} ≤ 2*(t/b) := by
  let V := ∑ i, a i ^ 2
  let s := Real.sqrt V
  have hs : b ≤ s := Real.le_sqrt_of_sq_le hv
  have hp := hb.trans_le hs
  let f (i : Fin N) := a i / s
  have hf : ∑ i, f i ^ 2 = 1 := by
    have he : s^2 = V := Real.sq_sqrt ((sq_nonneg _).trans hv)
    simp_rw [f,div_pow,← Finset.sum_div]
    change V / s^2 = 1
    rw [← he,div_self (by positivity : s^2 ≠ 0)]
  have hm : gaussianCoefficientMeasure.map (gaussianFiniteForm f) = gaussianReal 0 1 := by
    rw [gaussianFiniteForm_map_eq_gaussianReal]
    congr 1
    exact Subtype.ext hf
  have he (g : Path) : gaussianFiniteForm f g = gaussianFiniteForm a g / s := by
    simp only [f,gaussianFiniteForm,Finset.sum_div,div_mul_eq_mul_div]
  have hd := standard_interval_density (-(t/b)) (t/b) (neg_le_self (by positivity))
  rw [← hm,Measure.map_apply (measurable_gaussianFiniteForm _) measurableSet_Icc,
    sub_neg_eq_add,← two_mul] at hd
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply le_trans _ hd
  apply measure_mono
  intro g hg
  rw [mem_preimage,mem_Icc,← abs_le,he,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hg hp.le).trans (div_le_div_of_nonneg_left ht hb hs)

theorem alternating_gaussian :
    MeasurePreserving alternatingKacCoefficients gaussianCoefficientMeasure
      gaussianCoefficientMeasure := by
  refine ⟨measurable_pi_lambda _ (fun _ => by unfold alternatingKacCoefficients; fun_prop),?_⟩
  have he := Measure.infinitePi_map_pi (fun _ : ℕ => gaussianReal 0 1)
    (f := fun i y => (-1:ℝ)^i * y) (fun _ => by fun_prop)
  have hh (j : ℕ) :
      (gaussianReal 0 1).map (fun x => (-1:ℝ)^j*x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply Subtype.ext
    change ((-1:ℝ)^j)^2 = 1
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  simp_rw [hh] at he
  exact he

end KacChapterSeven
