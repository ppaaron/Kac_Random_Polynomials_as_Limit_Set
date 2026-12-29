import KacLimitSet2611.GaussianCoefficientSpace

/-! An exponential bound for the event that some coefficient exceeds a linear envelope. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KacLimitSet2611

private theorem gaussianCoefficient_abs_tail_le (j : ℕ) (A : ℝ) :
    gaussianCoefficientMeasure {ω | A < |ω j|} ≤
      ENNReal.ofReal (2 * Real.exp (1/2 - A)) := by
  let X := gaussianCoefficient j
  have hX := gaussianCoefficient_hasLaw j
  have hint (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) gaussianCoefficientMeasure := by
    change Integrable ((fun x : ℝ => Real.exp (t*x)) ∘ X) gaussianCoefficientMeasure
    rw [← integrable_map_measure
      (show AEStronglyMeasurable (fun x : ℝ => Real.exp (t*x)) (gaussianCoefficientMeasure.map X)
        from (by fun_prop : Continuous (fun x : ℝ => Real.exp (t*x))).aestronglyMeasurable)
      hX.aemeasurable, hX.map_eq]
    exact integrable_exp_mul_gaussianReal t
  have hcgf (t : ℝ) : cgf X gaussianCoefficientMeasure t = t^2 / 2 := by
    simpa using cgf_gaussianReal hX.map_eq t
  have hup : gaussianCoefficientMeasure.real {ω | A ≤ X ω} ≤ Real.exp (1/2 - A) := by
    have h := measure_ge_le_exp_cgf A (by norm_num : (0 : ℝ) ≤ 1) (hint 1)
    convert h using 2
    rw [hcgf]
    ring
  have hlo : gaussianCoefficientMeasure.real {ω | X ω ≤ -A} ≤ Real.exp (1/2 - A) := by
    have h := measure_le_le_exp_cgf (-A) (by norm_num : (-1 : ℝ) ≤ 0) (hint (-1))
    convert h using 2
    rw [hcgf]
    ring
  have hset : {ω : ℕ → ℝ | A < |ω j|} ⊆ {ω | A ≤ X ω} ∪ {ω | X ω ≤ -A} := by
    intro ω hω
    change A < |X ω| at hω
    rcases lt_abs.mp hω with h | h
    · exact Or.inl h.le
    · apply Or.inr
      change X ω ≤ -A
      linarith
  have hto (s : Set (ℕ → ℝ)) : ENNReal.ofReal (gaussianCoefficientMeasure.real s) =
      gaussianCoefficientMeasure s := ENNReal.ofReal_toReal (measure_ne_top _ _)
  calc
    _ ≤ gaussianCoefficientMeasure ({ω | A ≤ X ω} ∪ {ω | X ω ≤ -A}) := measure_mono hset
    _ ≤ gaussianCoefficientMeasure {ω | A ≤ X ω} +
        gaussianCoefficientMeasure {ω | X ω ≤ -A} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (1/2 - A)) + ENNReal.ofReal (Real.exp (1/2 - A)) :=
      add_le_add (by rw [← hto]; exact ENNReal.ofReal_le_ofReal hup)
        (by rw [← hto]; exact ENNReal.ofReal_le_ofReal hlo)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem gaussianCoefficient_envelope_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      gaussianCoefficientMeasure {ω | ∃ j : ℕ, T * ((j : ℝ) + 1) < |ω j|} ≤
        ENNReal.ofReal (C * Real.exp (-T)) := by
  let q := Real.exp (-1)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let C := (2 * Real.exp (1/2)) * (1-q)⁻¹
  have hC : 0 ≤ C := mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
  refine ⟨C, hC, fun T hT => ?_⟩
  let B := (2 * Real.exp (1/2)) * Real.exp (-T)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let E := fun j : ℕ => {ω : ℕ → ℝ | T * ((j : ℝ) + 1) < |ω j|}
  have hE : {ω : ℕ → ℝ | ∃ j : ℕ, T * ((j : ℝ) + 1) < |ω j|} = ⋃ j, E j := by
    ext ω
    change (∃ j, ω ∈ E j) ↔ _
    exact mem_iUnion.symm
  have hbound (j : ℕ) : gaussianCoefficientMeasure (E j) ≤ ENNReal.ofReal (B*q^j) := by
    apply (gaussianCoefficient_abs_tail_le j _).trans
    apply ENNReal.ofReal_le_ofReal
    dsimp [B, q]
    rw [← Real.exp_nat_mul, mul_assoc (2 * Real.exp (1/2)), ← Real.exp_add,
      mul_assoc (2 : ℝ), ← Real.exp_add]
    have hj : (j : ℝ) ≤ T * j := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (Nat.cast_nonneg (α := ℝ) j)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  rw [hE]
  calc
    _ ≤ ∑' j, gaussianCoefficientMeasure (E j) := measure_iUnion_le E
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (B*q^j) := ENNReal.tsum_le_tsum hbound
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hq.le hq1).mul_left B),
        tsum_mul_left, tsum_geometric_of_lt_one hq.le hq1]
      congr 1
      dsimp [B, C]
      ring

end KacLimitSet2611
