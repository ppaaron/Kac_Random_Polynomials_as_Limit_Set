import KacChapterSeven.SymmetricMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem mark_integral_lower {a w : ℝ} (hw : 0 < w) (ha : 0 ≤ a)
    {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (1-w)*(w*alpha/2*(∫ x, f x ∂symmetricPart a)) ≤
      ∫ z in Icc (clockCut w a) w, signedAverage f w z ∂markExp := by
  let I := Icc (clockCut w a) w
  have hh (z : ℝ) : signedAverage f w z ∈ Icc (0:ℝ) 1 := by
    unfold signedAverage
    constructor <;> linarith only [(hb (markAmplitude w z-1)).1,(hb (markAmplitude w z-1)).2,
      (hb (-(markAmplitude w z-1))).1,(hb (-(markAmplitude w z-1))).2]
  have hI : Ioi 0 ∩ I = I :=
    inter_eq_self_of_subset_right fun _ hz => (clockCut_bounds hw ha).1.trans_le hz.1
  have he : (∫ z in I, signedAverage f w z ∂markExp) =
      ∫ z in I, Real.exp (-z)*signedAverage f w z := by
    rw [←integral_indicator measurableSet_Icc,markExp_integral]
    have eq : (fun z => Real.exp (-z)*I.indicator (signedAverage f w) z) =
        I.indicator (fun z => Real.exp (-z)*signedAverage f w z) := by
      ext z
      exact (indicator_mul_right I (fun z => Real.exp (-z)) (signedAverage f w)).symm
    rw [eq,setIntegral_indicator measurableSet_Icc,hI]
  rw [he,←uniform_marks hw ha hm (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2),
    ←integral_const_mul]
  have hi : IntegrableOn (signedAverage f w) I := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable
      (by unfold signedAverage markAmplitude; fun_prop)) 1
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hh z).1]; exact (hh z).2
  have hj : IntegrableOn (fun z => Real.exp (-z)*signedAverage f w z) I := by
    apply hi.bdd_mul (c:=1) (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((clockCut_bounds hw ha).1.le.trans hz.1))
  apply setIntegral_mono_on (hi.const_mul _) hj measurableSet_Icc
  intro z hz
  exact mul_le_mul_of_nonneg_right (by linarith only [hz.2,Real.add_one_le_exp (-z)]) (hh z).1

theorem restore_integral_lower {a w : ℝ} (hw : 0 < w) (ha : 0 ≤ a)
    {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    (1-w)*f y + (1-w)*(w*alpha/2*(∫ x, f x ∂symmetricPart a)) ≤
      ∫ z, f (restoreOne w 0 y z.1 z.2) ∂markExp.prod markCoin := by
  let F (z : ℝ × ℝ) := f (restoreOne w 0 y z.1 z.2)
  let G (z : ℝ) := ∫ u, F (z,u) ∂markCoin
  have hF : Measurable F := hm.comp ((restoreCoord_meas w 0).comp
    (measurable_const.prodMk measurable_id))
  have hi : Integrable F (markExp.prod markCoin) := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    exact ae_of_all _ fun z => by
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]; exact (hb _).2
  have hG : Integrable G markExp := hi.integral_prod_left
  have ht : (∫ z in Ioi w, G z ∂markExp) = Real.exp (-w)*f y := by
    rw [←markExp_tail hw.le,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    simp [G,F,restoreOne,not_le.mpr (show w < z from hz)]
  have hl : (∫ z in Icc (clockCut w a) w, G z ∂markExp) =
      ∫ z in Icc (clockCut w a) w, signedAverage f w z ∂markExp := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    unfold G
    rw [markCoin_integral]
    simp [F,restoreOne,hz.2,signedAverage]
  change _ ≤ ∫ z, F z ∂markExp.prod markCoin
  rw [integral_prod _ hi,←integral_add_compl measurableSet_Ioi hG,ht,compl_Ioi]
  apply add_le_add (mul_le_mul_of_nonneg_right
    (by linarith only [Real.add_one_le_exp (-w)]) (hb y).1)
  apply (mark_integral_lower hw ha hm hb).trans
  rw [←hl]
  exact setIntegral_mono_set hG.integrableOn (ae_of_all _ (fun _ => integral_nonneg
    (fun _ => (hb _).1))) (Eventually.of_forall (fun _ h => h.2))

end KacChapterSeven
