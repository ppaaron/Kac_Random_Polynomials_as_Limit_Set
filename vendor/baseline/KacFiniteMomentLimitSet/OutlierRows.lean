import KacFiniteMomentLimitSet.OutlierBudget
import KacLimitSet2611.KacPrefixReversal

set_option autoImplicit false

/-! Reversed-row form of B.10 and its finite-block Chernoff bound.
Only the coordinates within a row are independent. Different degrees
are allowed to use overlapping coefficients. -/

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def rowOutlierBudget (L : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), logarithmicOutlierCost L i
    (KacLimitSet2611.reverseCoefficientPrefix n ξ i)

theorem rowOutlierBudget_eq (L : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    rowOutlierBudget L n ξ =
      ∑ i ∈ range (n + 1), logarithmicOutlierCost L i (ξ (n - i)) := by
  unfold rowOutlierBudget
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  congr 1
  change ξ (if i ≤ n then n - i else i) = ξ (n - i)
  rw [if_pos hin]

theorem uniform_reversed_outlier_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p θ : ℝ}
    (hL : 0 < L) (hp : 2 < p) (hθ : 0 < θ) (hθp : θ < p / 2 - 1)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ξ => Real.exp (θ * rowOutlierBudget L n ξ))
        (KacLimitSet2611.iidCoefficientMeasure ν) ∧
      mgf (rowOutlierBudget L n) (KacLimitSet2611.iidCoefficientMeasure ν) θ ≤ C := by
  obtain ⟨C, hC, h⟩ := uniform_logarithmic_outlier_budget hL hp hθ hθp hM
  refine ⟨C, hC, ?_⟩
  intro n
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let f (ξ : ℕ → ℝ) := Real.exp (θ * ∑ i ∈ range (n + 1), logarithmicOutlierCost L i (ξ i))
  have hm : Measurable f := by
    apply Measurable.exp
    apply Measurable.const_mul
    exact Finset.measurable_sum _ (fun i _ => (measurable_outlierCost _ _).comp (measurable_pi_apply i))
  have hMP := KacLimitSet2611.measurePreserving_reverseCoefficientPrefix ν n
  have hI : Integrable f (P.map (KacLimitSet2611.reverseCoefficientPrefix n)) := by
    rw [hMP.map_eq]
    exact (h (n + 1)).1
  have hLaw : HasLaw (KacLimitSet2611.reverseCoefficientPrefix n) P P :=
    ⟨hMP.measurable.aemeasurable, hMP.map_eq⟩
  refine ⟨hI.comp_measurable hMP.measurable, ?_⟩
  calc
    _ = ∫ ξ, f ξ ∂P := hLaw.integral_comp hm.aestronglyMeasurable
    _ ≤ C := (h (n + 1)).2

theorem finite_block_outlier_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p θ : ℝ}
    (hL : 0 < L) (hp : 2 < p) (hθ : 0 < θ) (hθp : θ < p / 2 - 1)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (t : ℝ),
      (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | ∃ n ∈ S, t ≤ rowOutlierBudget L n ξ} ≤
          (S.card : ℝ) * C * Real.exp (-(θ * t)) := by
  obtain ⟨C, hC, h⟩ := uniform_reversed_outlier_budget hL hp hθ hθp hM
  refine ⟨C, hC, ?_⟩
  intro S t
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  have he : {ξ | ∃ n ∈ S, t ≤ rowOutlierBudget L n ξ} =
      ⋃ n : S, {ξ | t ≤ rowOutlierBudget L n ξ} := by
    ext ξ
    simp
  rw [he]
  calc
    _ ≤ ∑ n : S, P.real {ξ | t ≤ rowOutlierBudget L n ξ} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _n : S, C * Real.exp (-(θ * t)) := by
      apply Finset.sum_le_sum
      intro n _
      have htail := measure_ge_le_exp_mul_mgf (X := rowOutlierBudget L n) t hθ.le (h n).1
      exact htail.trans (by
        rw [neg_mul]
        nlinarith only [(h n).2, Real.exp_pos (-(θ * t))])
    _ = _ := by simp [mul_assoc]

/-- Equation (B.38), in fact for every integer block scale K >= 1.
There is no independence hypothesis between different rows. -/
theorem block_logarithmic_outlier_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p D : ℝ}
    (hL : 0 < L) (hp : 2 < p) (hD : 0 < D)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ K : ℕ, 0 < K →
      (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | ∃ n ∈ Finset.Ico K (2 * K), A * Real.log (K : ℝ) ≤ rowOutlierBudget L n ξ} ≤
          C * Real.exp (-D * Real.log (K : ℝ)) := by
  let θ := (p / 2 - 1) / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθp : θ < p / 2 - 1 := by dsimp [θ]; linarith
  obtain ⟨C, hC, htail⟩ := finite_block_outlier_tail hL hp hθ hθp hM
  let A := (D + 1) / θ
  have hA : 0 < A := div_pos (by linarith) hθ
  have hθA : θ * A = D + 1 := by
    rw [mul_comm θ A]
    exact div_mul_cancel₀ (D + 1) hθ.ne'
  refine ⟨A, C, hA, hC, ?_⟩
  intro K hK
  have hcard : (Finset.Ico K (2 * K)).card = K := by rw [Nat.card_Ico]; omega
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  refine (htail (Finset.Ico K (2 * K)) (A * Real.log (K : ℝ))).trans_eq ?_
  rw [hcard]
  calc
    _ = C * (Real.exp (Real.log (K : ℝ)) * Real.exp (-(θ * (A * Real.log (K : ℝ))))) := by
      rw [Real.exp_log hKpos]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      rw [← mul_assoc, hθA]
      ring

theorem ae_dyadic_outlier_budget
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L p : ℝ}
    (hL : 0 < L) (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
        rowOutlierBudget L n ξ < A * Real.log ((2 ^ b : ℕ) : ℝ) := by
  obtain ⟨A, C, hA, hC, htail⟩ := block_logarithmic_outlier_tail hL hp zero_lt_one hM
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let E (b : ℕ) := {ξ | ∃ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
    A * Real.log ((2 ^ b : ℕ) : ℝ) ≤ rowOutlierBudget L n ξ}
  have hBound (b : ℕ) : P.real (E b) ≤ C * (1 / 2 : ℝ) ^ b := by
    have h := htail (2 ^ b) (pow_pos (by norm_num : 0 < (2 : ℕ)) b)
    have he : Real.exp (-(1 : ℝ) * Real.log ((2 ^ b : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ b := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log (by positivity), Nat.cast_pow, ← inv_pow]
      norm_num
    simpa only [he] using h
  have hs : Summable (fun b => P.real (E b)) :=
    ((summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left C).of_nonneg_of_le
      (fun _ => measureReal_nonneg) hBound
  refine ⟨A, hA, ?_⟩
  filter_upwards [KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hs] with ξ hξ
  filter_upwards [hξ] with b hb n hn
  exact lt_of_not_ge (fun h => hb ⟨n, hn, h⟩)

end KacFiniteMomentLimitSet
