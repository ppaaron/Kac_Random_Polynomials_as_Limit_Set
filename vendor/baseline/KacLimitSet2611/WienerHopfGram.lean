import KacLimitSet2611.GramDeterminantLimit
import KacLimitSet2611.WienerHopfRate

/-! Actual feature Gram matrices and their certified positive determinant limit.
This defines the limit of the specified finite-rank sections; its stochastic
interpretation and a general Fredholm determinant calculus are separate obligations. -/

open Matrix MeasureTheory Finset Filter
open scoped Topology

namespace KacLimitSet2611

noncomputable def whGramMatrix (L : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1/Real.pi) • Matrix.gram ℝ (fun i : Fin N => whFeatureL2 L i)

noncomputable def whGramSectionDet (L q : ℝ) (N : ℕ) : ℝ :=
  gramSectionDet (whFeatureL2 L) (q/Real.pi) N

noncomputable def whGramDetLimit (L q : ℝ) : ℝ :=
  gramDetLimit (whFeatureL2 L) (q/Real.pi)

theorem whGramMatrix_apply (L : ℝ) (N : ℕ) (i j : Fin N) :
    whGramMatrix L N i j = (1/Real.pi)*inner ℝ (whFeatureL2 L i) (whFeatureL2 L j) := rfl

theorem whGramMatrix_posSemidef (L : ℝ) (N : ℕ) : (whGramMatrix L N).PosSemidef :=
  (Matrix.posSemidef_gram ℝ _).smul (by positivity)

theorem whGramSectionDet_eq_det (L q : ℝ) (N : ℕ) :
    whGramSectionDet L q N = (1+q • whGramMatrix L N).det := by
  unfold whGramSectionDet gramSectionDet
  congr 1
  ext i j
  simp [whGramMatrix, div_eq_mul_inv, mul_assoc]

theorem whGramMatrix_trace (L : ℝ) (N : ℕ) :
    (whGramMatrix L N).trace = ∑ n ∈ range N, ‖whRankOneTerm L n‖ := by
  simp only [Matrix.trace, Matrix.diag, whGramMatrix_apply, real_inner_self_eq_norm_sq,
    norm_whRankOneTerm]
  exact Fin.sum_univ_eq_sum_range (fun n => (1/Real.pi)*‖whFeatureL2 L n‖^2) N

theorem whGramSectionDet_empty (L q : ℝ) : whGramSectionDet L q 0 = 1 :=
  gramSectionDet_zero _ _

theorem whGramSectionDet_monotone (L q : ℝ) (hq : 0 ≤ q) :
    Monotone (whGramSectionDet L q) :=
  gramSectionDet_monotone _ _ (by positivity)

theorem whGramSectionDet_one_le (L q : ℝ) (hq : 0 ≤ q) (N : ℕ) :
    1 ≤ whGramSectionDet L q N := gramSectionDet_one_le _ _ (by positivity) N

theorem tendsto_whGramSectionDet (L q : ℝ) (hq : 0 ≤ q) :
    Tendsto (whGramSectionDet L q) atTop (𝓝 (whGramDetLimit L q)) :=
  tendsto_gramSectionDet _ _ (by positivity) (summable_whFeatureL2_energy L)

theorem tendsto_log_whGramSectionDet (L q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun N => Real.log (whGramSectionDet L q N)) atTop
      (𝓝 (Real.log (whGramDetLimit L q))) := by
  rw [whGramDetLimit, log_gramDetLimit]
  exact tendsto_gramSectionLog _ _ (by positivity) (summable_whFeatureL2_energy L)

theorem whGramDetLimit_bounds (L q : ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) :
    1 ≤ whGramDetLimit L q ∧ whGramDetLimit L q ≤ Real.exp (q*L/Real.pi) := by
  have hh := gramDetLimit_bounds (whFeatureL2 L) (q/Real.pi) (by positivity)
    (summable_whFeatureL2_energy L)
  rw [(hasSum_whFeatureL2_energy L hL).tsum_eq] at hh
  simpa only [whGramDetLimit, div_mul_eq_mul_div] using hh

theorem whGramDetLimit_pos (L q : ℝ) : 0 < whGramDetLimit L q := gramDetLimit_pos _ _

theorem whGramDetLimit_zero_tilt (L : ℝ) : whGramDetLimit L 0 = 1 := by
  have hh := gramDetLimit_bounds (whFeatureL2 L) (0/Real.pi) (by positivity)
    (summable_whFeatureL2_energy L)
  simp only [zero_div, zero_mul, Real.exp_zero] at hh
  simpa only [whGramDetLimit, zero_div] using le_antisymm hh.2 hh.1

theorem whGramDetLimit_zero_length (q : ℝ) (hq : 0 ≤ q) : whGramDetLimit 0 q = 1 := by
  have hh := whGramDetLimit_bounds 0 q le_rfl hq
  simp only [mul_zero, zero_div, Real.exp_zero] at hh
  exact le_antisymm hh.2 hh.1

/-- The logarithmic determinant error is controlled by the exact remaining positive trace. -/
theorem whGramDetLimit_log_tail (L q : ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) (N : ℕ) :
    0 ≤ Real.log (whGramDetLimit L q)-Real.log (whGramSectionDet L q N) ∧
    Real.log (whGramDetLimit L q)-Real.log (whGramSectionDet L q N) ≤
      q*(L/Real.pi-∑ n ∈ range N, ‖whRankOneTerm L n‖) := by
  have hh := gramLogLimit_tail_bounds (whFeatureL2 L) (q/Real.pi) (by positivity)
    (summable_whFeatureL2_energy L) N
  rw [(hasSum_whFeatureL2_energy L hL).tsum_eq] at hh
  rw [whGramDetLimit, log_gramDetLimit]
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  simp only [norm_whRankOneTerm, ← mul_sum]
  ring

theorem whGramDetLimit_log_error_geometric (L q : ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) (N : ℕ) :
    |Real.log (whGramDetLimit L q)-Real.log (whGramSectionDet L q N)| ≤
      (q*L/Real.pi)*(Real.tanh L ^ N)^2 := by
  obtain ⟨h0,h1⟩ := whGramDetLimit_log_tail L q hL hq N
  rw [abs_of_nonneg h0]
  rw [whFeatureSection_tail_mass_eq_integral L hL N] at h1
  have hh := mul_le_mul_of_nonneg_left (integral_tanh_feature_tail_le L hL N)
    (show 0 ≤ q/Real.pi by positivity)
  calc
    _ ≤ (q/Real.pi)*(∫ x, (Real.tanh x ^ N)^2 ∂whWindowMeasure L) := h1.trans_eq (by ring)
    _ ≤ (q/Real.pi)*(L*(Real.tanh L ^ N)^2) := hh
    _ = _ := by ring

end KacLimitSet2611
