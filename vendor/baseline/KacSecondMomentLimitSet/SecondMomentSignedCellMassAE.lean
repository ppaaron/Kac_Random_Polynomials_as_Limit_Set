import KacSecondMomentLimitSet.SecondMomentReversedCellMassAE
import KacSecondMomentLimitSet.SecondMomentExteriorPartition

set_option autoImplicit false

open MeasureTheory Set Finset Filter KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators

namespace KacSecondMomentLimitSet

theorem second_moment_signed_core_cell_mass_ae {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ b : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2^b) (2*2^b), ∀ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))),
        (F.card : ℝ) ≤ δ*dyadicLogScale b →
        (∑ i ∈ F, reversedSignedRootCount ξ n
          (Icc (Real.tanh (3*Real.log (dyadicLogScale b)+(i.val : ℝ)))
            (Real.tanh (3*Real.log (dyadicLogScale b)+(i.val : ℝ)+1)))) ≤ ε*dyadicLogScale b := by
  obtain ⟨δ,hδ,hMass⟩ := second_moment_reversed_core_short_cell_ae hM hMean hSecond (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hMass] with ξ hξ
  filter_upwards [hξ] with b hb
  intro n hn F hF
  have hPos := hb n hn false F hF
  have hNeg := hb n hn true F hF
  have hPoly (t : Bool) : kacPolynomial (signedKacCoefficients (rowSign t) (reverseCoefficientPrefix n ξ)) n =
      kacPolynomial (signedKacCoefficients (rowSign t) (reverseKacCoefficients n ξ)) n :=
    kacPolynomial_weighted_reversePrefix_eq (fun i => (rowSign t)^i) ξ n
  rw [hPoly false] at hPos
  rw [hPoly true] at hNeg
  simp only [rowSign,Bool.false_eq_true,↓reduceIte,signedKacCoefficients_one_eq,signedKacCoefficients_neg_one_eq] at hPos hNeg
  simp only [reversedSignedRootCount,sum_add_distrib]
  linarith only [hPos,hNeg]

end KacSecondMomentLimitSet
