import KacChapterSeven.OutwardExterior

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem upper_layer_weight {k : ℕ} (hk : 16000 ≤ scale k) (i : ℕ) :
    (∫ x, weight x ∂outwardLayer (i+(k+1))) ≤ 6 * decay^i / height k := by
  let a := scale (i+(k+1))
  let b := 2^i * Real.exp (4000 * scale k)
  have h₁ : 0 < scale k := by linarith
  have ha : 0 < a := zero_lt_one.trans_le (scale_one_le _)
  have hb : 0 < b := by unfold b; positivity
  have hh : b^2 ≤ a := scale_gap hk i
  have ht : b^(-alpha) ≤ decay^i / height k := by
    unfold b
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.exp_mul,
      show 4000 * scale k * -alpha = -scale k by unfold alpha; ring,
      Real.exp_neg,← Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),
      Real.rpow_mul_natCast (by norm_num),div_eq_mul_inv]
    exact le_rfl
  have hb' : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (by positivity))
  have hle : 1/b ≤ decay^i / height k := by
    rw [one_div,← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hb' (by norm_num [alpha])).trans ht
  have hh' : b ≤ a * (decay^i / height k) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hle ha.le)
    rw [mul_one_div, le_div_iff₀ hb,← sq]
    exact hh
  rw [outwardLayer, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_add_measure (symmetric_weight_integrable _) (positive_weight_integrable _),
    inv_mul_le_iff₀ ha]
  change (∫ x, weight x ∂symmetricPart a) + (∫ x, weight x ∂positivePart a) ≤ _
  rw [mul_div_assoc]
  change _ ≤ a * _
  linarith only [hb',hh',mul_le_mul_of_nonneg_left ht ha.le,
    symmetric_weight_bound ha.le hb,positivePart_weight_bound ha.le]

theorem raw_tail_test {k : ℕ} (hk : 16000 ≤ scale k) {f : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ x, |x| ≤ scale k → f x = 0) (hb : ∀ x, |f x| ≤ weight x) :
    |(∫ x, f x ∂rawOutward) - (∫ x, f x ∂positivePart (scale k)) / scale k| ≤
      6 * (1-decay)⁻¹ / height k := by
  have hn : 0 < scale k := by linarith
  have hi {μ : Measure ℝ} (h : Integrable weight μ) : Integrable f μ :=
    h.mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  let g := fun i => ∫ x, f x ∂outwardLayer i
  have hs : HasSum g (∫ x, f x ∂rawOutward) :=
    hasSum_integral_measure (hi raw_weight_integrable)
  have hsym (i : ℕ) (h : i ≤ k) : (∫ x, f x ∂symmetricPart (scale i)) = 0 := by
    rw [symmetricPart,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards with x hx
    rw [h0 x ((abs_le.mpr hx).trans (scale_strict.monotone h)),smul_zero]
  have he : ∑ i ∈ Finset.range k, g i = 0 := by
    apply Finset.sum_eq_zero
    intro i h
    have hi' := Finset.mem_range.mp h
    have ht : Real.exp (scale i) ≤ scale k := by
      apply le_trans _ (scale_strict.monotone hi')
      rw [scale]
      linarith [Real.add_one_le_exp (Real.exp (scale i))]
    have hz : (∫ x, f x ∂positivePart (scale i)) = 0 := by
      rw [positivePart,integral_smul_measure]
      have h : (∫ x in Ioo 0 (Real.exp (scale i)), f x) = 0 := by
        apply setIntegral_eq_zero_of_ae_eq_zero
        filter_upwards with x hx
        exact h0 x (by rw [abs_of_pos hx.1]; exact hx.2.le.trans ht)
      rw [h,smul_zero]
    unfold g
    rw [outwardLayer,integral_smul_measure,integral_add_measure
      (hi (symmetric_weight_integrable _)) (hi (positive_weight_integrable _)),
      hsym i hi'.le,hz,zero_add,smul_zero]
  have hmain : g k = (∫ x, f x ∂positivePart (scale k)) / scale k := by
    unfold g
    rw [outwardLayer,integral_smul_measure,integral_add_measure
      (hi (symmetric_weight_integrable _)) (hi (positive_weight_integrable _)),
      hsym k le_rfl,zero_add,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),div_eq_inv_mul]
  have hu (i : ℕ) : ‖g (i+(k+1))‖ ≤ 6*decay^i/height k :=
    (norm_integral_le_integral_norm f).trans
      ((integral_mono (hi (layer_weight_integrable _)).norm (layer_weight_integrable _) hb).trans
        (upper_layer_weight hk i))
  have hac : 0 ≤ decay := by linarith [decay_range.1]
  have ht := ((hasSum_geometric_of_lt_one hac decay_range.2).mul_left 6).div_const (height k)
  have hg := (summable_nat_add_iff (k+1)).mpr hs.summable
  have hbound := Summable.tsum_le_tsum hu hg.norm ht.summable
  rw [ht.tsum_eq] at hbound
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add (k+1),Finset.sum_range_succ,he,zero_add,
    hmain,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hg.norm).trans hbound

end KacChapterSeven
