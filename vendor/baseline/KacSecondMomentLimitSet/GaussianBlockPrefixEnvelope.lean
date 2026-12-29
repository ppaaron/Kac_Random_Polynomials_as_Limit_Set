import KacSecondMomentLimitSet.PrefixMaximalSubgaussian
import KacLimitSet2611.GaussianForwardSignedLaw

set_option autoImplicit false

open MeasureTheory KacLimitSet2611 Set Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem gaussian_shifted_signed_prefix_maximal_tail (l N : ℕ) {σ M : ℝ}
    (hσ : |σ| = 1) (hM : 4 ≤ M) :
    gaussianCoefficientMeasure.real {g | ∃ j ≤ N,
      M*Real.sqrt ((N : ℝ)+1) ≤ |∑ i ∈ range j, σ^(l+i)*g (l+i)|} ≤
      4*Real.exp (-M^2/8) := by
  let F (g : ℕ → ℝ) : ℕ → ℝ := fun i => signedKacCoefficients σ g (l+i)
  have hPres : MeasurePreserving F gaussianCoefficientMeasure gaussianCoefficientMeasure :=
    (gaussian_tail_path_preserving l).comp (signedKacCoefficients_measurePreserving hσ)
  have hSet : MeasurableSet {g | ∃ j ≤ N, M*Real.sqrt ((N : ℝ)+1) ≤ |realPrefixSum gaussianCoefficient j g|} := by
    simp only [Set.setOf_exists]
    refine MeasurableSet.iUnion (fun j => ?_)
    by_cases hj : j ≤ N
    · simpa only [hj,true_and] using
        measurableSet_le measurable_const (measurable_realPrefixSum measurable_gaussianCoefficient j).abs
    · simp only [hj,false_and,Set.setOf_false,MeasurableSet.empty]
  have hEq := congrArg ENNReal.toReal (hPres.measure_preimage hSet.nullMeasurableSet)
  change gaussianCoefficientMeasure.real (F ⁻¹' _) = gaussianCoefficientMeasure.real _ at hEq
  have hBase := gaussian_prefix_maximal_subgaussian_tail N hM
  rw [←hEq] at hBase
  convert hBase using 1

theorem gaussian_finite_block_prefix_envelope (B : Finset ℕ) (l N : ℕ → ℕ) {M : ℝ} (hM : 4 ≤ M) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussianCoefficientMeasure.real E ≤ 8*(B.card : ℝ)*Real.exp (-M^2/8) ∧
      ∀ g ∉ E, ∀ b ∈ B, ∀ σ : ℝ, |σ| = 1 → ∀ j ≤ N b,
        |∑ i ∈ range j, σ^(l b+i)*g (l b+i)| < M*Real.sqrt ((N b : ℝ)+1) := by
  let E (b : ℕ) (s : Bool) : Set (ℕ → ℝ) := {g | ∃ j ≤ N b,
    M*Real.sqrt ((N b : ℝ)+1) ≤ |∑ i ∈ range j, (if s then -1 else 1 : ℝ)^(l b+i)*g (l b+i)|}
  have hE (b : ℕ) (s : Bool) : MeasurableSet (E b s) := by
    dsimp only [E]
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    by_cases hj : j ≤ N b
    · simpa only [hj,true_and] using measurableSet_le measurable_const (Finset.measurable_sum _
        (fun i _ => measurable_const.mul (measurable_pi_apply (l b+i)))).abs
    · simp only [hj,false_and,Set.setOf_false,MeasurableSet.empty]
  refine ⟨⋃ b ∈ (B : Set ℕ), ⋃ s : Bool, E b s,?_,?_,?_⟩
  · exact MeasurableSet.biUnion (Set.to_countable _) (fun b _ => MeasurableSet.iUnion (hE b))
  · have hUnion := measureReal_biUnion_finset_le (μ := gaussianCoefficientMeasure) B (fun b => ⋃ s : Bool, E b s)
    refine hUnion.trans ?_
    calc
      _ ≤ ∑ _b ∈ B, 8*Real.exp (-M^2/8) := by
        apply sum_le_sum
        intro b hb
        have hBool := measureReal_iUnion_fintype_le (μ := gaussianCoefficientMeasure) (fun s : Bool => E b s)
        have hTail (s : Bool) : gaussianCoefficientMeasure.real (E b s) ≤ 4*Real.exp (-M^2/8) :=
          gaussian_shifted_signed_prefix_maximal_tail (l b) (N b) (by cases s <;> norm_num) hM
        exact hBool.trans ((Finset.sum_le_sum (s := Finset.univ) (fun s _ => hTail s)).trans_eq (by simp; ring))
      _ = _ := by simp; ring
  · intro g hg b hb σ hσ j hj
    have hσCases : σ = 1 ∨ σ = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ
    rcases hσCases with rfl | rfl
    · have hNo : g ∉ E b false := fun h => hg (by simp only [Set.mem_iUnion]; exact ⟨b,hb,false,h⟩)
      exact lt_of_not_ge (fun h => hNo ⟨j,hj,by simpa only [Bool.false_eq_true,ite_false] using h⟩)
    · have hNo : g ∉ E b true := fun h => hg (by simp only [Set.mem_iUnion]; exact ⟨b,hb,true,h⟩)
      exact lt_of_not_ge (fun h => hNo ⟨j,hj,by simpa only [ite_true] using h⟩)

end KacSecondMomentLimitSet
