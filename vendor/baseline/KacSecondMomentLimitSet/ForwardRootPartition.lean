import KacSecondMomentLimitSet.SignedCoreTailTransfer
import KacFiniteMomentLimitSet.ReversedRootPartition
import KacLimitSet2611.KacSymmetricRootCounts

set_option autoImplicit false

open Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def forwardSignedRootCount (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) : ℝ :=
  (realRootCount (kacPolynomial ξ n) A : ℝ) +
    (realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) A : ℝ)

theorem forwardSignedRootCount_binary_sum (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    (∑ σ : Bool, (realRootCount (kacPolynomial (fun i => kacBinaryPhase σ i * ξ i) n) A : ℝ)) = forwardSignedRootCount ξ n A := by
  have hh := sum_binary_phase_root_counts ξ n A
  unfold forwardSignedRootCount
  exact_mod_cast hh

theorem forwardSignedRootCount_rowSign_sum (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    forwardSignedRootCount ξ n A =
      (realRootCount (kacPolynomial (signedKacCoefficients (rowSign false) ξ) n) A : ℝ) +
      (realRootCount (kacPolynomial (signedKacCoefficients (rowSign true) ξ) n) A : ℝ) := by
  simp only [rowSign, Bool.false_eq_true, ↓reduceIte, signedKacCoefficients_one_eq, signedKacCoefficients_neg_one_eq,
    forwardSignedRootCount]

theorem forwardSignedRootCount_mono (ξ : ℕ → ℝ) (n : ℕ) {A B : Set ℝ} (hAB : A ⊆ B) :
    forwardSignedRootCount ξ n A ≤ forwardSignedRootCount ξ n B :=
  add_le_add (Nat.cast_le.mpr (realRootCount_mono _ hAB)) (Nat.cast_le.mpr (realRootCount_mono _ hAB))

theorem forwardSignedRootCount_split_le (ξ : ℕ → ℝ) (n : ℕ) (a m b : ℝ) :
    forwardSignedRootCount ξ n (Icc a b) ≤
      forwardSignedRootCount ξ n (Icc a m) + forwardSignedRootCount ξ n (Icc m b) := by
  have hPos := Nat.cast_le (α := ℝ).mpr (realRootCount_Icc_split_le (kacPolynomial ξ n) a m b)
  have hNeg := Nat.cast_le (α := ℝ).mpr (realRootCount_Icc_split_le (kacPolynomial (alternatingKacCoefficients ξ) n) a m b)
  push_cast at hPos hNeg
  unfold forwardSignedRootCount
  linarith only [hPos, hNeg]

theorem forwardSignedRootCount_core (ξ : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    forwardSignedRootCount ξ n (Icc (Real.tanh a) (Real.tanh b)) = signedPolynomialWindowCount ξ n a b := by
  simp only [forwardSignedRootCount, signedPolynomialWindowCount, signedKacCoefficients_one_eq, signedKacCoefficients_neg_one_eq]

theorem innerRootCount_three_part_upper (ξ : ℕ → ℝ) (n : ℕ) (L R : ℝ) :
    (realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) ≤
      forwardSignedRootCount ξ n (Icc 0 (Real.tanh L)) +
      signedPolynomialWindowCount ξ n L R + forwardSignedRootCount ξ n (Icc (Real.tanh R) 1) := by
  have hFullNat := realRootCount_Icc_split_le (kacPolynomial ξ n) (-1) 0 1
  have hReflect := realRootCount_endpoint_reflect n ξ 0
  simp only [neg_zero] at hReflect
  rw [hReflect] at hFullNat
  have hFull : (realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) ≤ forwardSignedRootCount ξ n (Icc 0 1) := by
    unfold forwardSignedRootCount
    exact_mod_cast hFullNat.trans_eq (Nat.add_comm _ _)
  have hLeft := forwardSignedRootCount_split_le ξ n 0 (Real.tanh L) 1
  have hRight := forwardSignedRootCount_split_le ξ n (Real.tanh L) (Real.tanh R) 1
  rw [forwardSignedRootCount_core] at hRight
  linarith only [hFull, hLeft, hRight]

theorem signed_core_count_le_inner {ξ : ℕ → ℝ} {n : ℕ}
    (hP : kacPolynomial ξ n ≠ 0) (hN : kacPolynomial (alternatingKacCoefficients ξ) n ≠ 0)
    {L R : ℝ} (hL : 0 < L) :
    signedPolynomialWindowCount ξ n L R ≤ (realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) := by
  have hTanh : 0 < Real.tanh L := by simpa only [Real.tanh_zero] using real_tanh_strictMono hL
  have hEq := realRootCount_symmetricIcc_eq_add hP hN (b := Real.tanh R) hTanh
  have hSub : Icc (-Real.tanh R) (-Real.tanh L) ∪ Icc (Real.tanh L) (Real.tanh R) ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨(by linarith only [hx.1, Real.tanh_lt_one R]), by linarith only [hx.2, Real.neg_one_lt_tanh L]⟩
    · exact ⟨(Real.neg_one_lt_tanh L).le.trans hx.1, hx.2.trans (Real.tanh_lt_one R).le⟩
  have hh := realRootCount_mono (kacPolynomial ξ n) hSub
  rw [hEq] at hh
  rw [← forwardSignedRootCount_core]
  unfold forwardSignedRootCount
  exact_mod_cast hh

end KacSecondMomentLimitSet
