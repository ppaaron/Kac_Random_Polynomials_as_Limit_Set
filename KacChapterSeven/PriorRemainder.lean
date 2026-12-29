import KacChapterSeven.PreviousLayers

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def priorRemainder := normalizer * (6*(1-decay)⁻¹)

theorem priorRemainder_pos : 0 < priorRemainder :=
  mul_pos normalizer_pos (mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr decay_range.2)))

theorem prior_remainder {k : ℕ} (hk : 16000 ≤ scale k) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ weight x) :
    |(∫ x, f x ∂outwardY) - (∫ x, f x ∂prior (k+1))| ≤ priorRemainder / height k := by
  have hi {μ : Measure ℝ} (h : Integrable weight μ) : Integrable f μ :=
    h.mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  let g := fun i => ∫ x, f x ∂outwardLayer i
  have hs : HasSum g (∫ x, f x ∂rawOutward) :=
    hasSum_integral_measure (hi raw_weight_integrable)
  have hu (i : ℕ) : ‖g (i+(k+1))‖ ≤ 6*decay^i/height k :=
    (norm_integral_le_integral_norm f).trans
      ((integral_mono (hi (layer_weight_integrable _)).norm (layer_weight_integrable _) hb).trans
        (upper_layer_weight hk i))
  have hac : 0 ≤ decay := by linarith [decay_range.1]
  have ht := ((hasSum_geometric_of_lt_one hac decay_range.2).mul_left 6).div_const (height k)
  have hg := (summable_nat_add_iff (k+1)).mpr hs.summable
  have hbound := Summable.tsum_le_tsum hu hg.norm ht.summable
  rw [ht.tsum_eq] at hbound
  rw [prior,outwardY,integral_smul_measure,integral_smul_measure,
    integral_finset_sum_measure (fun i _ => hi (layer_weight_integrable i)),
    smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul]
  change |normalizer| * |(∫ x, f x ∂rawOutward) - ∑ i ∈ Finset.range (k+1), g i| ≤ _
  rw [abs_of_pos normalizer_pos,←hs.tsum_eq,←hs.summable.sum_add_tsum_nat_add (k+1),
    add_sub_cancel_left,priorRemainder,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hg.norm).trans hbound) normalizer_pos.le

theorem prior_mass_lower {k : ℕ} (hk : 16000 ≤ scale k) :
    1 - layerClock k - (normalizer+priorRemainder)/height k ≤ priorMass k := by
  letI := outwardY_probability
  have h := prior_remainder hk (measurable_const (a:=(1:ℝ))) (fun x => by simp [weight])
  rw [integral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] at h
  have hh : 1-priorMass (k+1) ≤ priorRemainder/height k := (le_abs_self _).trans h
  have hp : 0 < scale k := by linarith
  have he : priorMass (k+1) = priorMass k + (layerClock k-clockCut (layerClock k) (scale k)) +
      normalizer * ((scale k)⁻¹ * (height k)⁻¹) := by
    have he' : (positivePart (scale k)).real univ = (height k)⁻¹ := by
      rw [positivePart,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
        positivePart_constant,Measure.restrict_apply_univ,←measureReal_def,Real.volume_real_Ioo,
        sub_zero,max_eq_left (Real.exp_pos _).le,height]
      field_simp
    letI : IsFiniteMeasure (positivePart (scale k)) := by unfold positivePart; infer_instance
    have hn : (rawOutward univ)⁻¹ = ENNReal.ofReal normalizer :=
      (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr raw_mass_pos.ne')).symm
    rw [priorMass,prior_succ,outwardLayer,smul_add,smul_add,←markPart_layer,←add_assoc,hn,
      measureReal_add_apply,measureReal_add_apply,markPart_total (layerClock_pos k) hp.le]
    congr 1
    rw [mass_smul_real normalizer_pos.le,mass_smul_real (by positivity),he']
  have h₁ := inv_le_one_of_one_le₀ (scale_one_le k)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (inv_nonneg.mpr (height_pos k).le) h₁) normalizer_pos.le
  rw [add_div,div_eq_mul_inv]
  linarith only [h₂,he,hh,(clockCut_bounds (layerClock_pos k) hp.le).1]

end KacChapterSeven
