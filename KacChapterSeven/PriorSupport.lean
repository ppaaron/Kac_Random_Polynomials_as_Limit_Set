import KacChapterSeven.PriorMean

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem prior_support (k : ℕ) : ∀ᵐ x ∂priorLaw (k+1), |x| ≤ height k := by
  let B := {x : ℝ | ¬|x| ≤ height k}
  have h (i : ℕ) (hi : i ∈ Finset.range (k+1)) : outwardLayer i B = 0 := by
    have hs : scale i ≤ scale k := scale_strict.monotone
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hh : scale k ≤ height k := by
      unfold height
      linarith [Real.add_one_le_exp (scale k)]
    have h₁ : symmetricPart (scale i) B = 0 := by
      apply nonpos_iff_eq_zero.mp
      apply (symPart_le _ B).trans
      rw [Measure.restrict_apply' measurableSet_Icc,show B ∩ Icc (-scale i) (scale i) = ∅ from
        eq_empty_of_forall_notMem (fun x hx => hx.1 ((abs_le.mpr hx.2).trans (hs.trans hh))),
        measure_empty]
    have h₂ : positivePart (scale i) B = 0 := by
      rw [positivePart,Measure.smul_apply,Measure.restrict_apply' measurableSet_Ioo,
        show B ∩ Ioo 0 (Real.exp (scale i)) = ∅ from eq_empty_of_forall_notMem (fun x hx =>
          hx.1 (by rw [abs_of_pos hx.2.1]; exact hx.2.2.le.trans (Real.exp_le_exp.mpr hs))),
        measure_empty,smul_zero]
    rw [outwardLayer,Measure.smul_apply,Measure.add_apply,h₁,h₂,add_zero,smul_zero]
  rw [ae_iff]
  change priorLaw (k+1) B = 0
  rw [priorLaw,Measure.smul_apply,prior,Measure.smul_apply,Measure.finset_sum_apply,
    Finset.sum_eq_zero h,smul_zero,smul_zero]

theorem prior_spike {k : ℕ} (hp : 0 < priorMass (k+1)) :
    normalizer*(height k/scale k)/3 ≤ ∫ x, x^2 ∂priorLaw (k+1) := by
  letI := prior_prob hp
  have ha := zero_lt_one.trans_le (scale_one_le k)
  let ν := (rawOutward univ)⁻¹ • ENNReal.ofReal (scale k)⁻¹ • positivePart (scale k)
  have hd : ν ≤ priorLaw (k+1) := by
    have h : ν ≤ prior (k+1) := by
      rw [prior_succ,outwardLayer,smul_add,smul_add]
      exact Measure.le_add_left (Measure.le_add_left le_rfl)
    have h' := mass_smul_mono (priorMass_le (k+1)) (priorLaw (k+1))
    rw [priorLaw_eq hp,ENNReal.ofReal_one,one_smul] at h'
    exact h.trans h'
  have hi : Integrable (fun x => x^2) (priorLaw (k+1)) := by
    apply Integrable.of_bound (by fun_prop) (height k^2)
    filter_upwards [prior_support k] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  apply le_trans _ (integral_mono_measure hd (ae_of_all _ (fun x => sq_nonneg x)) hi)
  unfold ν
  rw [integral_smul_measure,integral_smul_measure,positivePart_square,smul_eq_mul,
    smul_eq_mul,ENNReal.toReal_ofReal (by positivity),height,normalizer]
  exact le_of_eq (by ring)

theorem prior_square_large (C : ℝ) :
    ∀ᶠ k in atTop, C ≤ ∫ x, x^2 ∂priorLaw (k+1) := by
  filter_upwards [scale_tendsto.eventually ((Real.tendsto_exp_div_pow_atTop 1).eventually
    (eventually_ge_atTop (3*C/normalizer))),(tendsto_add_atTop_nat 1).eventually prior_half]
    with k h hp
  simp only [pow_one] at h
  apply le_trans _ (prior_spike (by linarith : 0 < priorMass (k+1)))
  unfold height
  linarith only [(div_le_iff₀ normalizer_pos).mp h]

end KacChapterSeven
