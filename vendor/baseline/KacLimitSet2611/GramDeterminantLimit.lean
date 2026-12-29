import KacLimitSet2611.GramDeterminantSequence

/-! A positive determinant limit with a certified logarithmic tail error.
No convergence assumption is made: square-summable feature energy proves it. -/

open Matrix Finset Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def gramLogLimit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) : ℝ :=
  ⨆ N, Real.log (gramSectionDet u c N)

noncomputable def gramDetLimit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) : ℝ :=
  Real.exp (gramLogLimit u c)

theorem gramSectionLog_bddAbove {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (hs : Summable (fun n => ‖u n‖^2)) :
    BddAbove (range (fun N => Real.log (gramSectionDet u c N))) := by
  refine ⟨c*(∑' n, ‖u n‖^2), ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (gramSectionLog_bounds u c hc N).2.trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun n _ => sq_nonneg _)) hc)

theorem tendsto_gramSectionLog {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (hs : Summable (fun n => ‖u n‖^2)) :
    Tendsto (fun N => Real.log (gramSectionDet u c N)) atTop (𝓝 (gramLogLimit u c)) :=
  tendsto_atTop_ciSup (gramSectionLog_monotone u c hc) (gramSectionLog_bddAbove u c hc hs)

theorem gramLogLimit_tail_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (hs : Summable (fun n => ‖u n‖^2)) (N : ℕ) :
    0 ≤ gramLogLimit u c-Real.log (gramSectionDet u c N) ∧
    gramLogLimit u c-Real.log (gramSectionDet u c N) ≤
      c*((∑' n, ‖u n‖^2)-(∑ n ∈ range N, ‖u n‖^2)) := by
  constructor
  · exact sub_nonneg.mpr (le_ciSup (gramSectionLog_bddAbove u c hc hs) N)
  · apply le_of_tendsto_of_tendsto
      ((tendsto_gramSectionLog u c hc hs).sub_const (Real.log (gramSectionDet u c N)))
      ((hs.hasSum.tendsto_sum_nat.sub_const (∑ n ∈ range N, ‖u n‖^2)).const_mul c)
    filter_upwards [eventually_ge_atTop N] with M hNM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
    exact gramSectionLog_increment_le u c hc N k

theorem gramLogLimit_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (hs : Summable (fun n => ‖u n‖^2)) :
    0 ≤ gramLogLimit u c ∧ gramLogLimit u c ≤ c*(∑' n, ‖u n‖^2) := by
  simpa only [gramSectionDet_zero, Real.log_one, sub_zero, sum_range_zero]
    using gramLogLimit_tail_bounds u c hc hs 0

theorem gramDetLimit_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) : 0 < gramDetLimit u c :=
  Real.exp_pos _

theorem log_gramDetLimit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) :
    Real.log (gramDetLimit u c) = gramLogLimit u c := Real.log_exp _

theorem tendsto_gramSectionDet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (hs : Summable (fun n => ‖u n‖^2)) :
    Tendsto (gramSectionDet u c) atTop (𝓝 (gramDetLimit u c)) := by
  simpa only [Function.comp_def, Real.exp_log (gramSectionDet_pos u c hc _)] using
    (Real.continuous_exp.tendsto (gramLogLimit u c)).comp (tendsto_gramSectionLog u c hc hs)

theorem gramDetLimit_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c)
    (hs : Summable (fun n => ‖u n‖^2)) :
    1 ≤ gramDetLimit u c ∧ gramDetLimit u c ≤ Real.exp (c*(∑' n, ‖u n‖^2)) := by
  obtain ⟨h0,h1⟩ := gramLogLimit_bounds u c hc hs
  exact ⟨Real.one_le_exp_iff.mpr h0, Real.exp_le_exp.mpr h1⟩

end KacLimitSet2611
