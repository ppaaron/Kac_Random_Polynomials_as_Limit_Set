import KacSecondMomentLimitSet.SignedIidFunctionPrefixTail
import KacSecondMomentLimitSet.SecondMomentBasics
import KacLimitSet2611.KacIntervalParity
import KacLimitSet2611.KacPrefixReversal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

def endpointCoefficientRow (reverse : Bool) (n : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  if reverse then reverseCoefficientPrefix n ξ else ξ

theorem endpointCoefficientRow_preserving {ν : Measure ℝ} [IsProbabilityMeasure ν] (reverse : Bool) (n : ℕ) :
    MeasurePreserving (endpointCoefficientRow reverse n) (iidCoefficientMeasure ν) (iidCoefficientMeasure ν) := by
  cases reverse
  · exact MeasurePreserving.id _
  · exact measurePreserving_reverseCoefficientPrefix ν n

theorem reversed_signed_prefix_bound (ξ : ℕ → ℝ) {σ H : ℝ} (hσ : |σ| = 1) (M n j : ℕ)
    (hn : n + 1 ≤ M) (hj : j ≤ n + 1)
    (hPrefix : ∀ k ≤ M, |∑ i ∈ range k, σ ^ i * ξ i| ≤ H) :
    |∑ i ∈ range j, σ ^ i * reverseCoefficientPrefix n ξ i| ≤ 2 * H := by
  have hReverse : (∑ i ∈ range j, σ ^ i * reverseCoefficientPrefix n ξ i) =
      kacSignedPrefixDifference (reverseKacCoefficients n ξ) (reverseKacCoefficients n (fun _ => 0)) σ j := by
    unfold kacSignedPrefixDifference
    apply sum_congr rfl
    intro i hi
    have hin : i ≤ n := by have hh := Finset.mem_range.mp hi; omega
    change σ ^ i * ξ (if i ≤ n then n - i else i) = σ ^ i * (ξ (n - i) - 0)
    rw [if_pos hin, sub_zero]
  rw [hReverse, abs_kacSignedPrefixDifference_reverse_eq_interval ξ (fun _ => 0) hσ hj,
    kacSignedIntervalDifference_eq_prefix_sub ξ (fun _ => 0) σ (Nat.sub_le _ _)]
  simp only [kacSignedPrefixDifference, sub_zero]
  exact (abs_sub _ _).trans ((add_le_add (hPrefix (n + 1) hn)
    (hPrefix (n + 1 - j) ((Nat.sub_le _ _).trans hn))).trans_eq (by ring))

theorem second_moment_endpoint_prefix_good
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {M : ℕ} (hMpos : 0 < M) {H : ℝ} (hH : 0 < H) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤ 2 * (M : ℝ) / H ^ 2 ∧
      ∀ ξ ∉ E, ∀ n : ℕ, n + 1 ≤ M → ∀ reverse σ : Bool, ∀ j ≤ n + 1,
        |∑ i ∈ range j, (β σ) ^ i * endpointCoefficientRow reverse n ξ i| ≤ 2 * H := by
  classical
  let u := H / Real.sqrt (M : ℝ)
  have hMreal : 0 < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hRoot : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMreal
  have hu : 0 < u := div_pos hH hRoot
  let Bad : Set (ℕ → ℝ) := {ξ | ∃ j ≤ M, ∃ σ : Bool, H ≤ |∑ i ∈ range j, (β σ) ^ i * ξ i|}
  have hTail : (iidCoefficientMeasure ν).real Bad ≤ 2 * (M : ℝ) / H ^ 2 := by
    have hh := signed_iid_function_prefix_tail (fun x : ℝ => x) measurable_id
      (finite_second_moment_memLp hM) hMean β hβ hu hMpos
    have hThreshold : u * Real.sqrt (M : ℝ) = H := div_mul_cancel₀ _ hRoot.ne'
    simp only [id_eq, hSecond, mul_one, hThreshold] at hh
    refine hh.trans_eq ?_
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt hMreal.le]
    field_simp [hH.ne', hMreal.ne']
  obtain ⟨E, hSub, hMeas, hMeasure⟩ := exists_measurable_superset (iidCoefficientMeasure ν) Bad
  have hProb : (iidCoefficientMeasure ν).real E ≤ 2 * (M : ℝ) / H ^ 2 := by
    change ((iidCoefficientMeasure ν) E).toReal ≤ _
    rw [hMeasure]
    exact hTail
  refine ⟨E, hMeas, hProb, ?_⟩
  intro ξ hξ n hn reverse σ j hj
  have hPrefix (k : ℕ) (hk : k ≤ M) : |∑ i ∈ range k, (β σ) ^ i * ξ i| ≤ H :=
    (lt_of_not_ge (fun h => hξ (hSub ⟨k, hk, σ, h⟩))).le
  cases reverse
  · exact (hPrefix j (hj.trans hn)).trans (by linarith only [hH])
  · exact reversed_signed_prefix_bound ξ (hβ σ) M n j hn hj hPrefix

end KacSecondMomentLimitSet
