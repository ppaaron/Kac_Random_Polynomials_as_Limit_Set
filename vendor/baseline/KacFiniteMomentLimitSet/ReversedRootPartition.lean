import KacFiniteMomentLimitSet.KacBinaryPhases
import KacFiniteMomentLimitSet.FiniteMomentSublinearTanhAE
import KacFiniteMomentLimitSet.FiniteMomentSparseCoreUpper
import KacLimitSet2611.KacEndpointRootBounds

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def reversedSignedRootCount (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) : ℝ :=
  (realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n) A : ℝ) +
    (realRootCount (kacPolynomial (alternatingKacCoefficients (reverseKacCoefficients n ξ)) n) A : ℝ)

theorem sum_binary_reversed_root_counts (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    (∑ σ : Bool, (realRootCount (kacPolynomial
      (fun i => kacBinaryPhase σ i * reverseCoefficientPrefix n ξ i) n) A : ℝ)) =
      reversedSignedRootCount ξ n A := by
  have h : (∑ σ : Bool, realRootCount (kacPolynomial
      (fun i => kacBinaryPhase σ i * reverseCoefficientPrefix n ξ i) n) A) =
      realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n) A +
      realRootCount (kacPolynomial (alternatingKacCoefficients (reverseKacCoefficients n ξ)) n) A := by
    simp_rw [kacPolynomial_weighted_reversePrefix_eq]
    exact sum_binary_phase_root_counts _ _ _
  dsimp only [reversedSignedRootCount]
  exact_mod_cast h

theorem reversedSignedRootCount_split_le (ξ : ℕ → ℝ) (n : ℕ) (a m b : ℝ) :
    reversedSignedRootCount ξ n (Icc a b) ≤
      reversedSignedRootCount ξ n (Icc a m) + reversedSignedRootCount ξ n (Icc m b) := by
  have hPos := Nat.cast_le (α := ℝ).mpr (realRootCount_Icc_split_le
    (kacPolynomial (reverseKacCoefficients n ξ) n) a m b)
  have hNeg := Nat.cast_le (α := ℝ).mpr (realRootCount_Icc_split_le
    (kacPolynomial (alternatingKacCoefficients (reverseKacCoefficients n ξ)) n) a m b)
  push_cast at hPos hNeg
  dsimp only [reversedSignedRootCount]
  linarith only [hPos, hNeg]

theorem exteriorRootCount_le_reversed_signed_unit (ξ : ℕ → ℝ) (n : ℕ) :
    (realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ) ≤ reversedSignedRootCount ξ n (Icc 0 1) := by
  have hSub : Ioo (-1 : ℝ) 1 \ {0} ⊆ Icc (-1 : ℝ) 1 := fun _ hx => ⟨hx.1.1.le, hx.1.2.le⟩
  have hWhole := (realRootCount_mono (kacPolynomial (reverseKacCoefficients n ξ) n) hSub).trans
    (realRootCount_Icc_split_le (kacPolynomial (reverseKacCoefficients n ξ) n) (-1) 0 1)
  rw [realRootCount_reverse_unit_eq_exterior] at hWhole
  have hReflect := realRootCount_endpoint_reflect n (reverseKacCoefficients n ξ) 0
  simp only [neg_zero] at hReflect
  rw [hReflect] at hWhole
  dsimp only [reversedSignedRootCount]
  exact_mod_cast (hWhole.trans_eq (Nat.add_comm _ _))

theorem reversedSignedRootCount_endpoint (ξ : ℕ → ℝ) (n : ℕ) :
    reversedSignedRootCount ξ n (Icc (Real.tanh (gaussianFiniteCoreEndpoint n)) 1) =
      (kacEndpointRootCount n (reverseKacCoefficients n ξ) : ℝ) := by
  simp only [reversedSignedRootCount, kacEndpointRootCount, kacPositiveEndpointRootCount, Nat.cast_add]

theorem reversedSignedRootCount_core (q : ℝ → ℕ) (ξ : ℕ → ℝ) (b n : ℕ) :
    reversedSignedRootCount ξ n
      (Icc (Real.tanh (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ)))
        (Real.tanh (sparseCoreRight (dyadicLogScale b)))) = sparseCorePolynomialRootCount q ξ b n := by
  simp only [reversedSignedRootCount, sparseCorePolynomialRootCount,
    signedKacCoefficients_one_eq, signedKacCoefficients_neg_one_eq]

theorem exteriorRootCount_four_part_upper (ξ : ℕ → ℝ) (n : ℕ) (L R U : ℝ) :
    (realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ) ≤
      reversedSignedRootCount ξ n (Icc 0 (Real.tanh L)) +
      reversedSignedRootCount ξ n (Icc (Real.tanh L) (Real.tanh R)) +
      reversedSignedRootCount ξ n (Icc (Real.tanh R) (Real.tanh U)) +
      reversedSignedRootCount ξ n (Icc (Real.tanh U) 1) := by
  have h₀ := exteriorRootCount_le_reversed_signed_unit ξ n
  have h₁ := reversedSignedRootCount_split_le ξ n 0 (Real.tanh L) 1
  have h₂ := reversedSignedRootCount_split_le ξ n (Real.tanh L) (Real.tanh R) 1
  have h₃ := reversedSignedRootCount_split_le ξ n (Real.tanh R) (Real.tanh U) 1
  linarith only [h₀, h₁, h₂, h₃]

end KacFiniteMomentLimitSet
