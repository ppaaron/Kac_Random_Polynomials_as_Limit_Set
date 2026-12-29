import KacFiniteMomentLimitSet.BernoulliExponential
import KacFiniteMomentLimitSet.SparseOutliers
import KacLimitSet2611.KacPrefixReversal

set_option autoImplicit false

/-! Exponential moments of the retained support in a single reversed row.
Only coefficients inside that row are used as independent random variables. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def forwardRetainedCount (m n : ℕ) (p : ℝ) (ξ : ℕ → ℝ) : ℝ := by
  classical
  exact (((range (n + 1)).filter (fun j => sparseCutoff m p j < |ξ j|)).card : ℝ)

theorem forwardRetainedCount_eq_sum (m n : ℕ) (p : ℝ) (ξ : ℕ → ℝ) :
    forwardRetainedCount m n p ξ =
      ∑ j ∈ range (n + 1), {η : ℕ → ℝ | sparseCutoff m p j < |η j|}.indicator (fun _ => (1 : ℝ)) ξ := by
  classical
  simp only [forwardRetainedCount, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Set.indicator_apply, mem_setOf_eq] <;> push_cast <;> rfl

theorem forwardRetainedCount_measurable (m n : ℕ) (p : ℝ) :
    Measurable (forwardRetainedCount m n p) := by
  have hEq : forwardRetainedCount m n p = fun ξ =>
      ∑ j ∈ range (n + 1), {η : ℕ → ℝ | sparseCutoff m p j < |η j|}.indicator (fun _ => (1 : ℝ)) ξ :=
    funext (forwardRetainedCount_eq_sum m n p)
  rw [hEq]
  exact Finset.measurable_sum _ (fun j _ => measurable_const.indicator
    (measurableSet_lt measurable_const (measurable_pi_apply j).abs))

theorem forward_retained_count_exponential_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p θ : ℝ} (hp : 2 < p) (hθ : 0 ≤ θ) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    Integrable (fun ξ => Real.exp (θ * forwardRetainedCount m n p ξ))
      (KacLimitSet2611.iidCoefficientMeasure ν) ∧
      mgf (forwardRetainedCount m n p) (KacLimitSet2611.iidCoefficientMeasure ν) θ ≤
        Real.exp ((Real.exp θ - 1) * (1 + 1 / tailExponent p) *
          (∫ x : ℝ, |x| ^ p ∂ν) * (m : ℝ) ^ (-tailExponent p)) := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let E (j : ℕ) := {ξ : ℕ → ℝ | sparseCutoff m p j < |ξ j|}
  let e (j : ℕ) := {x : ℝ | sparseCutoff m p j < |x|}
  have he (j : ℕ) : MeasurableSet (e j) := measurableSet_lt measurable_const measurable_id.abs
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_lt measurable_const (measurable_pi_apply j).abs
  have hind : iIndepFun (fun j => (E j).indicator (fun _ => (1 : ℝ))) P := by
    have h := (KacLimitSet2611.iidCoefficient_independent ν).comp
      (fun j => (e j).indicator (fun _ => (1 : ℝ))) (fun j => measurable_const.indicator (he j))
    convert h using 1
  have hOne (j : ℕ) : P.real (E j) ≤
      (∫ x : ℝ, |x| ^ p ∂ν) * ((m : ℝ) + j) ^ (-(1 + tailExponent p)) := by
    simpa only [Nat.add_sub_cancel_left] using retained_coordinate_probability_le hm hp hM (j + j) j
  have hSum : (∑ j ∈ range (n + 1), P.real (E j)) ≤
      (1 + 1 / tailExponent p) * (∫ x : ℝ, |x| ^ p ∂ν) * (m : ℝ) ^ (-tailExponent p) := by
    calc
      _ ≤ ∑ j ∈ range (n + 1), (∫ x : ℝ, |x| ^ p ∂ν) *
          ((m : ℝ) + j) ^ (-(1 + tailExponent p)) := Finset.sum_le_sum (fun j _ => hOne j)
      _ = (∫ x : ℝ, |x| ^ p ∂ν) * ∑ j ∈ range (n + 1),
          ((m : ℝ) + j) ^ (-(1 + tailExponent p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (∫ x : ℝ, |x| ^ p ∂ν) * ∑' j : ℕ, ((m : ℝ) + j) ^ (-(1 + tailExponent p)) :=
        mul_le_mul_of_nonneg_left ((summable_sparse_tail m hp).sum_le_tsum _ (fun _ _ => by positivity))
          (integral_nonneg (fun _ => by positivity))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (tsum_power_tail_le (tailExponent_pos hp) hm)
          (integral_nonneg (fun x : ℝ => Real.rpow_nonneg (abs_nonneg x) p) :
            0 ≤ ∫ x : ℝ, |x| ^ p ∂ν)
        convert h using 1 <;> ring
  have h := independent_event_count_exponential_bound E hE hind (range (n + 1)) θ
  dsimp only [E] at h
  simp_rw [← forwardRetainedCount_eq_sum] at h
  refine ⟨h.1, h.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hExp : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp hθ)
  convert mul_le_mul_of_nonneg_left hSum hExp using 1 <;> ring

theorem retained_count_exponential_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p θ : ℝ} (hp : 2 < p) (hθ : 0 ≤ θ) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    Integrable (fun ξ => Real.exp (θ * ((retainedSupport m p n ξ).card : ℝ)))
      (KacLimitSet2611.iidCoefficientMeasure ν) ∧
      mgf (fun ξ => ((retainedSupport m p n ξ).card : ℝ)) (KacLimitSet2611.iidCoefficientMeasure ν) θ ≤
        Real.exp ((Real.exp θ - 1) * (1 + 1 / tailExponent p) *
          (∫ x : ℝ, |x| ^ p ∂ν) * (m : ℝ) ^ (-tailExponent p)) := by
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let R := KacLimitSet2611.reverseCoefficientPrefix n
  have hR : MeasurePreserving R P P := KacLimitSet2611.measurePreserving_reverseCoefficientPrefix ν n
  have hEq : (fun ξ => ((retainedSupport m p n ξ).card : ℝ)) =
      fun ξ => forwardRetainedCount m n p (R ξ) := by
    funext ξ
    unfold retainedSupport forwardRetainedCount
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    apply Finset.filter_congr
    intro j hj
    have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    change _ < |ξ (n - j)| ↔ _ < |ξ (if j ≤ n then n - j else j)|
    rw [if_pos hjn]
  have h := forward_retained_count_exponential_bound hm hp hθ hM n
  have hMeas := ((forwardRetainedCount_measurable m n p).const_mul θ).exp
  have hEqApply (ξ : ℕ → ℝ) := congrFun hEq ξ
  have hI : Integrable (fun ξ => Real.exp (θ * forwardRetainedCount m n p ξ)) (P.map R) := by
    rw [hR.map_eq]
    exact h.1
  refine ⟨?_, ?_⟩
  · simpa only [hEqApply] using hI.comp_measurable hR.measurable
  change (∫ ξ, Real.exp (θ * ((retainedSupport m p n ξ).card : ℝ)) ∂P) ≤ _
  simp_rw [hEqApply]
  have hLaw : HasLaw R P P := ⟨hR.measurable.aemeasurable, hR.map_eq⟩
  exact (hLaw.integral_comp hMeas.aestronglyMeasurable).trans_le h.2

end KacFiniteMomentLimitSet
