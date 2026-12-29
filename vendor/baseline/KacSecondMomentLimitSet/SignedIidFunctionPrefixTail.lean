import KacLimitSet2611.ExponentialCoefficientLaw
import KacLimitSet2611.IndependentPrefixMaximal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 1000000 in
theorem signed_iid_function_prefix_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (f : ℝ → ℝ) (hf : Measurable f) (hLp : MemLp f 2 ν)
    (hMean : (∫ x : ℝ, f x ∂ν) = 0)
    (β : Bool → ℝ) (hβ : ∀ σ, |β σ| = 1) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n) :
    (iidCoefficientMeasure ν).real {ξ | ∃ j ≤ n, ∃ σ : Bool,
      u * Real.sqrt (n : ℝ) ≤ |∑ i ∈ range j, (β σ) ^ i * f (ξ i)|} ≤
      2 * (∫ x, (f x) ^ 2 ∂ν) / u ^ 2 := by
  let P := iidCoefficientMeasure ν
  let E (σ : Bool) : Set (ℕ → ℝ) := {ξ | ∃ j ≤ n,
    u * Real.sqrt (n : ℝ) ≤ |∑ i ∈ range j, (β σ) ^ i * f (ξ i)|}
  let v := ∫ x, (f x) ^ 2 ∂ν
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEach (σ : Bool) : P.real (E σ) ≤ v / u ^ 2 := by
    let Y (i : ℕ) (ξ : ℕ → ℝ) := (β σ) ^ i * f (ξ i)
    have hY (i : ℕ) : Measurable (Y i) :=
      ((hf).comp (measurable_pi_apply i)).const_mul _
    have hEval (i : ℕ) : MeasurePreserving (fun ξ : ℕ → ℝ => ξ i) P ν :=
      ⟨measurable_pi_apply i, (iidCoefficient_hasLaw ν i).map_eq⟩
    have hY₂ (i : ℕ) : MemLp (Y i) 2 P :=
      (hLp.comp_measurePreserving (hEval i)).const_mul _
    have hPull (i : ℕ) : (∫ ξ, f (ξ i) ∂P) = ∫ x, f x ∂ν :=
      (iidCoefficient_hasLaw ν i).integral_comp (hf).aestronglyMeasurable
    have hYmean (i : ℕ) : (∫ ξ, Y i ξ ∂P) = 0 := by
      rw [show (fun ξ => Y i ξ) = (fun ξ => (β σ) ^ i * f (ξ i)) from rfl,
        integral_const_mul, hPull i, hMean, mul_zero]
    have hYi : iIndepFun Y P :=
      (iidCoefficient_independent ν).comp (fun i x => (β σ) ^ i * f x)
        (fun i => (hf).const_mul _)
    have hYsq (i : ℕ) : (∫ ξ, (Y i ξ) ^ 2 ∂P) = v := by
      have hPhase : ((β σ) ^ i) ^ 2 = 1 := by
        have ha : |(β σ) ^ i| = 1 := by rw [abs_pow, hβ σ, one_pow]
        simpa only [sq_abs, one_pow] using congrArg (fun z : ℝ => z ^ (2 : ℕ)) ha
      simp only [Y, mul_pow, hPhase, one_mul]
      exact (iidCoefficient_hasLaw ν i).integral_comp ((hf).pow_const (2 : ℕ)).aestronglyMeasurable
    have hBound := independent_centered_max_prefix_prob_le hY hY₂ hYmean hYi n
      (mul_pos hu (Real.sqrt_pos.mpr hnpos))
    simp_rw [hYsq] at hBound
    have hEq : (∑ _i ∈ range n, v) / (u * Real.sqrt (n : ℝ)) ^ 2 = v / u ^ 2 := by
      simp only [sum_const, card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hnpos.le]
      field_simp [ne_of_gt hu, hnpos.ne'] <;> ring
    exact hBound.trans_eq hEq
  have hSub : {ξ : ℕ → ℝ | ∃ j ≤ n, ∃ σ : Bool,
      u * Real.sqrt (n : ℝ) ≤ |∑ i ∈ range j, (β σ) ^ i * f (ξ i)|} ⊆ ⋃ σ, E σ := by
    rintro ξ ⟨j, hj, σ, hσ⟩
    exact Set.mem_iUnion.mpr ⟨σ, j, hj, hσ⟩
  calc
    _ ≤ ∑ σ : Bool, P.real (E σ) := (measureReal_mono hSub).trans (measureReal_iUnion_fintype_le E)
    _ ≤ ∑ _σ : Bool, v / u ^ 2 := sum_le_sum (fun σ _ => hEach σ)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]; ring

end KacSecondMomentLimitSet
