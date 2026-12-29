import KacLimitSet2611.KacPrefixReversal
import KacLimitSet2611.GaussianForwardSignedLaw

set_option autoImplicit false

open Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def kacBinaryPhase (σ : Bool) (i : ℕ) : ℝ := if σ then (-1) ^ i else 1

theorem kacBinaryPhase_abs (σ : Bool) (i : ℕ) : |kacBinaryPhase σ i| = 1 := by
  cases σ <;> simp [kacBinaryPhase]

theorem kacPolynomial_weighted_reversePrefix_eq (a ξ : ℕ → ℝ) (n : ℕ) :
    kacPolynomial (fun i => a i * reverseCoefficientPrefix n ξ i) n =
      kacPolynomial (fun i => a i * reverseKacCoefficients n ξ i) n := by
  unfold kacPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  change Polynomial.C (a i * ξ (if i ≤ n then n - i else i)) * Polynomial.X ^ i =
    Polynomial.C (a i * ξ (n - i)) * Polynomial.X ^ i
  rw [if_pos hiN]

theorem sum_binary_phase_root_counts (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    (∑ σ : Bool, realRootCount (kacPolynomial (fun i => kacBinaryPhase σ i * ξ i) n) A) =
      realRootCount (kacPolynomial ξ n) A +
      realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) A := by
  simp [kacBinaryPhase, Nat.add_comm]
  rfl

theorem signedKacCoefficients_one_eq (ξ : ℕ → ℝ) : signedKacCoefficients 1 ξ = ξ := by
  ext i
  simp only [signedKacCoefficients, one_pow, one_mul]

theorem signedKacCoefficients_neg_one_eq (ξ : ℕ → ℝ) :
    signedKacCoefficients (-1) ξ = alternatingKacCoefficients ξ := rfl

end KacFiniteMomentLimitSet
