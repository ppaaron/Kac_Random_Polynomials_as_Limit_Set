import KacChapterSeven.ScaleTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def remSize (a : ℝ) (x : ℝ) := if |x| ≤ a then (0:ℝ) else |x|

theorem remSize_le (a x : ℝ) : remSize a x ≤ weight x := by
  unfold remSize weight
  split <;> linarith [abs_nonneg x]

theorem rem_integrable {μ : Measure ℝ} (h : Integrable (fun x : ℝ => x) μ) (a : ℝ) :
    Integrable (remSize a) μ := by
  refine h.abs.mono' ((Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_const measurable_id.abs).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  unfold remSize
  split <;> simp [abs_nonneg]

theorem rem_layer {μ : Measure ℝ} (h : Integrable weight μ) (a : ℝ) :
    Integrable (remSize a) μ := by
  refine h.mono' ((Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_const measurable_id.abs).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  unfold remSize weight
  split <;> simp
  linarith [abs_nonneg x]

theorem sym_rem_zero {a b : ℝ} (hab : a ≤ b) :
    (∫ x, remSize b x ∂symmetricPart a) = 0 := by
  rw [symmetricPart,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_eq_zero_of_ae_eq_zero
  filter_upwards with x hx
  simp [remSize,(abs_le.mpr hx).trans hab]

theorem earlier_rem_zero {i k : ℕ} (hi : i < k) :
    (∫ x, remSize (scale k) x ∂outwardLayer i) = 0 := by
  have ht : Real.exp (scale i) ≤ scale k := by
    apply le_trans _ (scale_strict.monotone hi)
    rw [scale]
    linarith [Real.add_one_le_exp (Real.exp (scale i))]
  have hp : (∫ x, remSize (scale k) x ∂positivePart (scale i)) = 0 := by
    rw [positivePart,integral_smul_measure]
    have h : (∫ x in Ioo 0 (Real.exp (scale i)), remSize (scale k) x) = 0 := by
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards with x hx
      simp [remSize,abs_of_pos hx.1,hx.2.le.trans ht]
    rw [h,smul_zero]
  rw [outwardLayer,integral_smul_measure,
    integral_add_measure (rem_layer (symmetric_weight_integrable _) _)
      (rem_layer (positive_weight_integrable _) _),
    sym_rem_zero (scale_strict.monotone hi.le),hp,zero_add,smul_zero]

def rawTailConstant : ℝ := 2 + 6 * (1-decay)⁻¹

theorem raw_tail_bound {k : ℕ} (hk : 16000 ≤ scale k) :
    (∫ x, remSize (scale k) x ∂rawOutward) ≤ rawTailConstant / scale k := by
  have hp : 0 < scale k := by linarith
  let f := fun i => ∫ x, remSize (scale k) x ∂outwardLayer i
  have hs : HasSum f (∫ x, remSize (scale k) x ∂rawOutward) :=
    hasSum_integral_measure (rem_integrable raw_first _)
  have h0 : ∑ i ∈ Finset.range k, f i = 0 :=
    Finset.sum_eq_zero fun i hi => earlier_rem_zero (Finset.mem_range.mp hi)
  have h1 : f k ≤ 2 / scale k := by
    rw [show f k = ∫ x, remSize (scale k) x ∂outwardLayer k by rfl,
      outwardLayer,integral_smul_measure,
      integral_add_measure (rem_layer (symmetric_weight_integrable _) _)
        (rem_layer (positive_weight_integrable _) _),
      sym_rem_zero le_rfl,zero_add,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((integral_mono (rem_layer (positive_weight_integrable _) _) (positive_weight_integrable _)
        (remSize_le _)).trans (positivePart_weight_bound hp.le)) (by positivity)
  have h2 (i : ℕ) : f (i+(k+1)) ≤ 6 * decay^i / scale k :=
    (integral_mono (rem_layer (layer_weight_integrable _) _) (layer_weight_integrable _)
      (remSize_le _)).trans (layer_weight_decay hk i)
  have hac : 0 ≤ decay := by linarith [decay_range.1]
  have htail := ((hasSum_geometric_of_lt_one hac decay_range.2).mul_left 6).div_const (scale k)
  have he := Summable.tsum_le_tsum h2 ((summable_nat_add_iff (k+1)).mpr hs.summable) htail.summable
  rw [htail.tsum_eq] at he
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add (k+1),Finset.sum_range_succ,h0,zero_add,
    rawTailConstant,add_div]
  exact add_le_add h1 he

end KacChapterSeven
