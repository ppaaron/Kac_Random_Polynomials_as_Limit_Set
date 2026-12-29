import KacFiniteMomentLimitSet.MomentReduction
import KacFiniteMomentLimitSet.PowerTail

set_option autoImplicit false

/-! First-moment part of the sparsity estimate (B.58). These estimates
use the actual retained exponents of the reversed coefficient row.
The explicit power bound is provided by integral comparison. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem measure_abs_gt_le_power_moment
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p τ : ℝ}
    (hp : 0 < p) (hτ : 0 < τ) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ν.real {x | τ < |x|} ≤ (∫ x : ℝ, |x| ^ p ∂ν) / τ ^ p := by
  have hsub : {x : ℝ | τ < |x|} ⊆ {x | τ ^ p ≤ |x| ^ p} := by
    intro x hx
    exact Real.rpow_le_rpow hτ.le hx.le hp.le
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg x) p)) hM (τ ^ p)
  apply (measureReal_mono hsub).trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hτ p)).mpr
  simpa only [mul_comm] using h

noncomputable def sparseCutoff (m : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ((m : ℝ) + (j : ℝ)) ^ (2 / (p + 2))

noncomputable def retainedSupport (m : ℕ) (p : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter (fun j => sparseCutoff m p j < |ξ (n - j)|)

theorem sparseCutoff_pos {m : ℕ} (hm : 0 < m) (p : ℝ) (j : ℕ) :
    0 < sparseCutoff m p j := Real.rpow_pos_of_pos (by positivity) _

theorem sparseCutoff_power {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 2 < p) (j : ℕ) :
    (sparseCutoff m p j) ^ p = ((m : ℝ) + (j : ℝ)) ^ (1 + tailExponent p) := by
  unfold sparseCutoff
  rw [← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ) + j)]
  congr 1
  rw [← (tailExponent_identities hp).1]
  ring

theorem retained_coordinate_probability_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n j : ℕ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real
      {ξ | sparseCutoff m p j < |ξ (n - j)|} ≤
      (∫ x : ℝ, |x| ^ p ∂ν) * ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p)) := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let E : Set ℝ := {x | sparseCutoff m p j < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hLaw := KacLimitSet2611.iidCoefficient_hasLaw ν (n - j)
  have hEval : Measurable (fun ξ : ℕ → ℝ => ξ (n - j)) := measurable_pi_apply (n - j)
  have he : P.real {ξ | sparseCutoff m p j < |ξ (n - j)|} = ν.real E := by
    calc
      _ = (P.map (fun ξ : ℕ → ℝ => ξ (n - j))).real E :=
        (map_measureReal_apply hEval hE).symm
      _ = _ := by rw [hLaw.map_eq]
  rw [he]
  refine (measure_abs_gt_le_power_moment (by linarith : 0 < p) (sparseCutoff_pos hm p j) hM).trans_eq ?_
  rw [sparseCutoff_power hm hp, Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + j), div_eq_mul_inv]

theorem retained_support_probability_le_finite_sum
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real {ξ | (retainedSupport m p n ξ).Nonempty} ≤
      (∫ x : ℝ, |x| ^ p ∂ν) *
        ∑ j ∈ range (n + 1), ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p)) := by
  classical
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  have he : {ξ | (retainedSupport m p n ξ).Nonempty} =
      ⋃ j : Fin (n + 1), {ξ | sparseCutoff m p j < |ξ (n - j)|} := by
    ext ξ
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨hjn, hcut⟩ := Finset.mem_filter.mp hj
      exact mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hjn⟩, hcut⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, hj⟩⟩
  rw [he]
  calc
    _ ≤ ∑ j : Fin (n + 1), P.real {ξ | sparseCutoff m p j < |ξ (n - j)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin (n + 1), (∫ x : ℝ, |x| ^ p ∂ν) *
        ((m : ℝ) + (j.val : ℝ)) ^ (-(1 + tailExponent p)) :=
      Finset.sum_le_sum (fun j _ => retained_coordinate_probability_le hm hp hM n j)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p))) (n + 1)

theorem summable_sparse_tail (m : ℕ) {p : ℝ} (hp : 2 < p) :
    Summable (fun j : ℕ => ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p))) := by
  have h := (summable_nat_add_iff m).mpr (Real.summable_nat_rpow.mpr
    (show -(1 + tailExponent p) < -1 by linarith [tailExponent_pos hp]))
  simpa only [Nat.cast_add, add_comm] using h

theorem retained_support_probability_uniform
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real {ξ | (retainedSupport m p n ξ).Nonempty} ≤
      (∫ x : ℝ, |x| ^ p ∂ν) *
        ∑' j : ℕ, ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p)) := by
  refine (retained_support_probability_le_finite_sum hm hp hM n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
  exact (summable_sparse_tail m hp).sum_le_tsum _
    (fun j _ => Real.rpow_nonneg (by positivity) _)

theorem retained_card_expectation_eq
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (m n : ℕ) (p : ℝ) :
    Integrable (fun ξ => ((retainedSupport m p n ξ).card : ℝ))
      (KacLimitSet2611.iidCoefficientMeasure ν) ∧
    (∫ ξ, ((retainedSupport m p n ξ).card : ℝ) ∂KacLimitSet2611.iidCoefficientMeasure ν) =
      ∑ j ∈ range (n + 1), (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | sparseCutoff m p j < |ξ (n - j)|} := by
  classical
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let E (j : ℕ) := {ξ : ℕ → ℝ | sparseCutoff m p j < |ξ (n - j)|}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    measurableSet_lt measurable_const (measurable_pi_apply (n - j)).abs
  have hI (j : ℕ) : Integrable ((E j).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator (hE j)
  have he : (fun ξ => ((retainedSupport m p n ξ).card : ℝ)) =
      fun ξ => ∑ j ∈ range (n + 1), (E j).indicator (fun _ => (1 : ℝ)) ξ := by
    funext ξ
    simp only [retainedSupport, E, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum, Set.indicator_apply, mem_setOf_eq] <;> push_cast <;> rfl
  rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => hI j), ?_⟩
  rw [integral_finset_sum _ (fun j _ => hI j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const 1 (hE j)]
  simp only [smul_eq_mul, mul_one]
  rfl

theorem retained_card_expectation_uniform
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (∫ ξ, ((retainedSupport m p n ξ).card : ℝ) ∂KacLimitSet2611.iidCoefficientMeasure ν) ≤
      (∫ x : ℝ, |x| ^ p ∂ν) *
        ∑' j : ℕ, ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p)) := by
  rw [(retained_card_expectation_eq ν m n p).2]
  calc
    _ ≤ ∑ j ∈ range (n + 1), (∫ x : ℝ, |x| ^ p ∂ν) *
        ((m : ℝ) + (j : ℝ)) ^ (-(1 + tailExponent p)) :=
      Finset.sum_le_sum (fun j _ => retained_coordinate_probability_le hm hp hM n j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
      exact (summable_sparse_tail m hp).sum_le_tsum _
        (fun j _ => Real.rpow_nonneg (by positivity) _)

theorem retained_card_expectation_power_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (∫ ξ, ((retainedSupport m p n ξ).card : ℝ) ∂KacLimitSet2611.iidCoefficientMeasure ν) ≤
      (1 + 1 / tailExponent p) * (∫ x : ℝ, |x| ^ p ∂ν) * (m : ℝ) ^ (-tailExponent p) := by
  refine (retained_card_expectation_uniform hm hp hM n).trans ?_
  have h := mul_le_mul_of_nonneg_left (tsum_power_tail_le (tailExponent_pos hp) hm)
    (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p) :
      0 ≤ ∫ x : ℝ, |x| ^ p ∂ν)
  convert h using 1 <;> ring

theorem retained_support_probability_power_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real {ξ | (retainedSupport m p n ξ).Nonempty} ≤
      (1 + 1 / tailExponent p) * (∫ x : ℝ, |x| ^ p ∂ν) * (m : ℝ) ^ (-tailExponent p) := by
  refine (retained_support_probability_uniform hm hp hM n).trans ?_
  have h := mul_le_mul_of_nonneg_left (tsum_power_tail_le (tailExponent_pos hp) hm)
    (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p) :
      0 ≤ ∫ x : ℝ, |x| ^ p ∂ν)
  convert h using 1 <;> ring

end KacFiniteMomentLimitSet
