import KacSecondMomentLimitSet.SecondMomentStandardCoreUpper
import KacSecondMomentLimitSet.SecondMomentDyadicEndpointAE
import KacSecondMomentLimitSet.InitialTanhAE
import KacFiniteMomentLimitSet.ReversedRootPartition

set_option autoImplicit false

open Set KacLimitSet2611 KacFiniteMomentLimitSet

namespace KacSecondMomentLimitSet

theorem signedPolynomialWindowCount_reverse (ξ : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    signedPolynomialWindowCount (reverseCoefficientPrefix n ξ) n a b =
      reversedSignedRootCount ξ n (Icc (Real.tanh a) (Real.tanh b)) := by
  have hPos : kacPolynomial (signedKacCoefficients 1 (reverseCoefficientPrefix n ξ)) n =
      kacPolynomial (reverseKacCoefficients n ξ) n := by
    rw [signedKacCoefficients_one_eq]
    simpa only [one_mul] using
      kacPolynomial_weighted_reversePrefix_eq (fun _ => 1) ξ n
  have hNeg : kacPolynomial (signedKacCoefficients (-1) (reverseCoefficientPrefix n ξ)) n =
      kacPolynomial (alternatingKacCoefficients (reverseKacCoefficients n ξ)) n :=
    kacPolynomial_weighted_reversePrefix_eq (fun i => (-1) ^ i) ξ n
  unfold signedPolynomialWindowCount reversedSignedRootCount
  rw [hPos, hNeg]

theorem reversedSignedRootCount_eq_sum_rowSigns (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    reversedSignedRootCount ξ n A =
      (realRootCount (kacPolynomial (fun j => (rowSign false) ^ j * endpointCoefficientRow true n ξ j) n) A : ℝ) +
      (realRootCount (kacPolynomial (fun j => (rowSign true) ^ j * endpointCoefficientRow true n ξ j) n) A : ℝ) := by
  have hOne : (fun j => (rowSign false) ^ j) = (fun _ : ℕ => (1 : ℝ)) := by
    funext j
    simp [rowSign]
  have hNeg : (fun j => (rowSign true) ^ j) = (fun j : ℕ => (-1 : ℝ) ^ j) := by
    funext j
    simp [rowSign]
  have hPos := kacPolynomial_weighted_reversePrefix_eq (fun _ => 1) ξ n
  simp only [one_mul] at hPos
  have hMinus := kacPolynomial_weighted_reversePrefix_eq (fun i => (-1) ^ i) ξ n
  simp only [hOne, hNeg, endpointCoefficientRow, ↓reduceIte, one_mul,
    hPos, hMinus, reversedSignedRootCount]
  rfl

theorem reversedSignedRootCount_mono (ξ : ℕ → ℝ) (n : ℕ) {A B : Set ℝ} (hAB : A ⊆ B) :
    reversedSignedRootCount ξ n A ≤ reversedSignedRootCount ξ n B :=
  add_le_add (Nat.cast_le.mpr (realRootCount_mono _ hAB)) (Nat.cast_le.mpr (realRootCount_mono _ hAB))

theorem exteriorRootCount_three_part_upper (ξ : ℕ → ℝ) (n : ℕ) (L R : ℝ) :
    (realRootCount (kacPolynomial ξ n) {x | 1 < |x|} : ℝ) ≤
      reversedSignedRootCount ξ n (Icc 0 (Real.tanh L)) +
      reversedSignedRootCount ξ n (Icc (Real.tanh L) (Real.tanh R)) +
      reversedSignedRootCount ξ n (Icc (Real.tanh R) 1) := by
  have hUnit := exteriorRootCount_le_reversed_signed_unit ξ n
  have hLeft := reversedSignedRootCount_split_le ξ n 0 (Real.tanh L) 1
  have hRight := reversedSignedRootCount_split_le ξ n (Real.tanh L) (Real.tanh R) 1
  linarith only [hUnit, hLeft, hRight]

end KacSecondMomentLimitSet
