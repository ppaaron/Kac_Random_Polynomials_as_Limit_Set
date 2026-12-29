import KacLimitSet2611.GramDeterminantStep

/-! Determinants of growing Gram sections and quantitative logarithmic increments. -/

open Matrix Finset

namespace KacLimitSet2611

noncomputable def gramSectionDet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (N : ℕ) : ℝ :=
  (1+c • Matrix.gram ℝ (fun i : Fin N => u i)).det

theorem gramSectionDet_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) : gramSectionDet u c 0 = 1 := by
  simp [gramSectionDet]

theorem gramSectionDet_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    0 < gramSectionDet u c N := (gram_shift_posDef _ c hc).det_pos

theorem gramSectionDet_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    gramSectionDet u c N ≤ gramSectionDet u c (N+1) ∧
    gramSectionDet u c (N+1) ≤ gramSectionDet u c N*(1+c*‖u N‖^2) := by
  have he : (1+c • Matrix.gram ℝ (fun i : Fin (N+1) => u i)).submatrix
      (finSumFinEquiv : Fin N ⊕ Fin 1 ≃ Fin (N+1)) finSumFinEquiv =
      1+c • Matrix.gram ℝ (Sum.elim (fun i : Fin N => u i) (fun _ : Fin 1 => u N)) := by
    ext i j
    simp only [Matrix.submatrix_add, Matrix.submatrix_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    cases i <;> cases j <;> simp [Matrix.gram_apply]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_submatrix_equiv_self] at hd
  simpa only [gramSectionDet, hd] using gram_det_append_bounds (fun i : Fin N => u i) (u N) c hc

theorem gramSectionDet_monotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) :
    Monotone (gramSectionDet u c) :=
  monotone_nat_of_le_succ (fun N => (gramSectionDet_step u c hc N).1)

theorem gramSectionDet_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    1 ≤ gramSectionDet u c N := by
  simpa only [gramSectionDet_zero] using gramSectionDet_monotone u c hc (Nat.zero_le N)

theorem gramSectionLog_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ Real.log (gramSectionDet u c (N+1))-Real.log (gramSectionDet u c N) ∧
    Real.log (gramSectionDet u c (N+1))-Real.log (gramSectionDet u c N) ≤ c*‖u N‖^2 := by
  have hp := gramSectionDet_pos u c hc N
  have hp' := gramSectionDet_pos u c hc (N+1)
  have hx : 0 < 1+c*‖u N‖^2 := by positivity
  obtain ⟨hlo,hhi⟩ := gramSectionDet_step u c hc N
  have hlo' := Real.log_le_log hp hlo
  have hhi' := Real.log_le_log hp' hhi
  rw [Real.log_mul hp.ne' hx.ne'] at hhi'
  have hlog := Real.log_le_sub_one_of_pos hx
  constructor <;> linarith

theorem gramSectionLog_monotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) :
    Monotone (fun N => Real.log (gramSectionDet u c N)) :=
  monotone_nat_of_le_succ (fun N => by linarith [(gramSectionLog_step u c hc N).1])

theorem gramSectionLog_increment_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (N M : ℕ) :
    Real.log (gramSectionDet u c (N+M))-Real.log (gramSectionDet u c N) ≤
      c*((∑ n ∈ range (N+M), ‖u n‖^2)-(∑ n ∈ range N, ‖u n‖^2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hh := (gramSectionLog_step u c hc (N+M)).2
      rw [Nat.add_succ, sum_range_succ]
      linarith

theorem gramSectionLog_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ Real.log (gramSectionDet u c N) ∧
    Real.log (gramSectionDet u c N) ≤ c*(∑ n ∈ range N, ‖u n‖^2) := by
  constructor
  · exact Real.log_nonneg (gramSectionDet_one_le u c hc N)
  · simpa only [zero_add, gramSectionDet_zero, Real.log_one, sub_zero, sum_range_zero]
      using gramSectionLog_increment_le u c hc 0 N

end KacLimitSet2611
