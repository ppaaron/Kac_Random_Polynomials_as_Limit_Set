import KacFiniteMomentLimitSet.IndependentSmallSupport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped ENNReal BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def zeroMaskedCoefficientArray {Ω : Type*} (X : ℕ → Ω → ℝ) (J : Finset ℕ)
    (i : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if i ∈ J then 0 else X i ω

theorem zeroMaskedCoefficientArray_measurable
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (J : Finset ℕ) :
    ∀ i, Measurable (zeroMaskedCoefficientArray X J i) := by
  classical
  intro i
  change Measurable (fun ω : Ω => if i ∈ J then (0 : ℝ) else X i ω)
  by_cases hi : i ∈ J
  · simpa only [if_pos hi] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  · simpa only [if_neg hi] using hX i

theorem zeroMaskedCoefficientArray_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hInd : iIndepFun X P) (J : Finset ℕ) :
    iIndepFun (zeroMaskedCoefficientArray X J) P := by
  classical
  apply hInd.comp (fun i x => if i ∈ J then 0 else x)
  intro i
  by_cases hi : i ∈ J
  · simpa only [if_pos hi] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
  · simpa only [if_neg hi] using (measurable_id : Measurable (fun x : ℝ => x))

theorem masked_first_small_nonzero_real_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (J : Finset ℕ) (n k : ℕ) (b : ℝ) {q : ℝ} (hq : 0 ≤ q) (hqOne : q ≤ 1)
    (hRatio : ∀ j < n, j ∉ J →
      P.real {ω | X j ω ≠ 0 ∧ |X j ω| < b} ≤ q * P.real {ω | X j ω ≠ 0}) :
    P.real ((fun ω i => zeroMaskedCoefficientArray X J i ω) ⁻¹' kacFirstSmallNonzeroEvent n k b) ≤ q ^ k := by
  classical
  let Y := zeroMaskedCoefficientArray X J
  have hY := zeroMaskedCoefficientArray_measurable X hX J
  have hYind := zeroMaskedCoefficientArray_independent X hInd J
  have hENN (j : ℕ) (hj : j < n) : P {ω | Y j ω ≠ 0 ∧ |Y j ω| < b} ≤
      ENNReal.ofReal q * P {ω | Y j ω ≠ 0} := by
    by_cases hi : j ∈ J
    · simp only [Y, zeroMaskedCoefficientArray, if_pos hi, ne_eq, not_true_eq_false,
        false_and, Set.setOf_false, measure_empty, mul_zero, le_refl]
    · have h := ENNReal.ofReal_le_ofReal (hRatio j hj hi)
      rw [ENNReal.ofReal_mul hq,
        ofReal_measureReal (μ := P) (s := {ω | X j ω ≠ 0 ∧ |X j ω| < b}) (measure_ne_top _ _),
        ofReal_measureReal (μ := P) (s := {ω | X j ω ≠ 0}) (measure_ne_top _ _)] at h
      simpa only [Y, zeroMaskedCoefficientArray, if_neg hi] using h
  have hBound := independent_first_small_nonzero_bound Y hY hYind n k b (ENNReal.ofReal_le_one.mpr hqOne) hENN
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hBound
  simpa only [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq] using h

theorem independent_no_anchor_real_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hInd : iIndepFun X P) (D : Finset ℕ) (b : ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hOne : ∀ i ∈ D, P.real {ω | |X i ω| < b} ≤ q) :
    P.real {ω | ∀ i ∈ D, |X i ω| < b} ≤ q ^ D.card := by
  have hSet : MeasurableSet {x : ℝ | |x| < b} := measurableSet_lt measurable_id.abs measurable_const
  have hEq : {ω | ∀ i ∈ D, |X i ω| < b} = ⋂ i ∈ D, X i ⁻¹' {x : ℝ | |x| < b} := by ext ω; simp
  rw [hEq, measureReal_def, hInd.measure_inter_preimage_eq_mul D (fun _ _ => hSet), ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _i ∈ D, q := Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) hOne
    _ = _ := Finset.prod_const q

end KacFiniteMomentLimitSet
