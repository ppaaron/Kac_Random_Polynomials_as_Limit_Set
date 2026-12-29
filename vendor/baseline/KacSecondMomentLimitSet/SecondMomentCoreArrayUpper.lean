import KacSecondMomentLimitSet.SecondMomentDyadicCoreTail
import KacFiniteMomentLimitSet.AeEventuallyFromExceptions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology

namespace KacSecondMomentLimitSet

theorem second_moment_core_array_ae_upper
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hM : FiniteSecondMoment ν)
    (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℕ → ℝ) (hW : ∀ n, MeasurePreserving (W n) P (iidCoefficientMeasure ν))
    (N : ℕ → ℕ) (a : ℕ → ℝ) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hGeometry : ∀ᶠ b : ℕ in atTop,
      (N b : ℝ) ≤ A * dyadicLogScale b ∧ 3 * Real.log (dyadicLogScale b) ≤ a b ∧
        a b + (N b : ℝ) + 1 / 2000 ≤ gaussianCoreRight (dyadicLogScale b)) :
    ∀ᵐ sample ∂P, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      signedPolynomialWindowCount (W n sample) n (a b) (a b + (N b : ℝ)) ≤
        (kacCriticalLevel + ε) * dyadicLogScale b := by
  classical
  obtain ⟨δ, hδ, hTail⟩ := second_moment_dyadic_core_count_tail hM hMean hSecond hA hε
  let Good (b : ℕ) (sample : Ω) : Prop := ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
    signedPolynomialWindowCount (W n sample) n (a b) (a b + (N b : ℝ)) ≤ (kacCriticalLevel + ε) * dyadicLogScale b
  have hExceptions : ∀ᶠ b : ℕ in atTop, ∃ E : Set Ω,
      P.real E ≤ Real.exp (-δ * dyadicLogScale b) ∧ ∀ sample ∉ E, Good b sample := by
    filter_upwards [hTail, hGeometry] with b hTail hGeometry
    let I := Finset.Ico (2 ^ b) (2 * 2 ^ b)
    let Bad (n : ℕ) := {ξ : ℕ → ℝ | (kacCriticalLevel + ε) * dyadicLogScale b ≤
      signedPolynomialWindowCount ξ n (a b) (a b + (N b : ℝ))}
    let E (n : I) : Set Ω := W n.val ⁻¹' Bad n.val
    have hEach (n : I) : P.real (E n) ≤ Real.exp (-(1 + δ) * dyadicLogScale b) :=
      (measureReal_preimage_le_of_preserving (hW n.val) (Bad n.val)).trans
        (hTail n.val n.property (N b) (a b) hGeometry.1 hGeometry.2.1 hGeometry.2.2)
    refine ⟨⋃ n : I, E n, ?_, ?_⟩
    · calc
        _ ≤ ∑ n : I, P.real (E n) := measureReal_iUnion_fintype_le E
        _ ≤ ∑ _n : I, Real.exp (-(1 + δ) * dyadicLogScale b) := sum_le_sum (fun n _ => hEach n)
        _ = Real.exp (-δ * dyadicLogScale b) := by
          have hCard : I.card = 2 ^ b := by dsimp only [I]; rw [Nat.card_Ico]; omega
          simp only [sum_const, card_univ, Fintype.card_coe, hCard, nsmul_eq_mul]
          rw [← dyadicLogScale_exp, ← Real.exp_add]
          congr 1
          ring
    · intro sample hOutside n hn
      apply (lt_of_not_ge ?_).le
      intro hBad
      exact hOutside (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hBad⟩)
  exact ae_eventually_of_eventually_summable_exceptions Good _ (summable_dyadicLogScale_exp hδ) hExceptions

end KacSecondMomentLimitSet
