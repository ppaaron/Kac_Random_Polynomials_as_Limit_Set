import KacLimitSet2611.KacEulerElimination

set_option autoImplicit false

/-! The exact deterministic cancellation behind Appendix B.1.
This module concerns distinct roots; the multiplicity version of (B.2)
is a separate obligation and is not inferred from this result. -/

open Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def sparsePart (J : Finset ℕ) (ξ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ J then ξ i else 0

theorem eulerEliminate_eq_zero_on_support (J : Finset ℕ) (ξ : ℕ → ℝ) :
    KacLimitSet2611.kacEulerEliminate J (sparsePart J ξ) = 0 := by
  classical
  funext i
  by_cases hi : i ∈ J
  · have hp : (∏ j ∈ J, ((i : ℝ) - j)) = 0 := by
      apply Finset.prod_eq_zero hi
      simp
    simp [KacLimitSet2611.kacEulerEliminate, hp]
  · simp [KacLimitSet2611.kacEulerEliminate, sparsePart, hi]

theorem eulerEliminate_add (J : Finset ℕ) (ξ ζ : ℕ → ℝ) :
    KacLimitSet2611.kacEulerEliminate J (ξ + ζ) =
      KacLimitSet2611.kacEulerEliminate J ξ + KacLimitSet2611.kacEulerEliminate J ζ := by
  funext i
  simp only [KacLimitSet2611.kacEulerEliminate, Pi.add_apply, mul_add]

theorem eulerEliminate_sparse_drift (J : Finset ℕ) (ξ ζ : ℕ → ℝ) :
    KacLimitSet2611.kacEulerEliminate J (ξ + sparsePart J ζ) =
      KacLimitSet2611.kacEulerEliminate J ξ := by
  rw [eulerEliminate_add, eulerEliminate_eq_zero_on_support, add_zero]

theorem distinct_root_count_sparse_deletion (J : Finset ℕ) (ξ ζ : ℕ → ℝ)
    (n : ℕ) (r : ℝ) {i : ℕ} (hin : i ≤ n) (hiJ : i ∉ J) (hξ : ξ i ≠ 0) :
    KacLimitSet2611.realRootCount
      (KacLimitSet2611.kacPolynomial (ξ + sparsePart J ζ) n) (Ioc 0 r) ≤
      KacLimitSet2611.realRootCount
        (KacLimitSet2611.kacPolynomial (KacLimitSet2611.kacEulerEliminate J ξ) n)
        (Ioc 0 r) + J.card := by
  have hne : (ξ + sparsePart J ζ) i ≠ 0 := by
    simpa [sparsePart, hiJ] using hξ
  have h := KacLimitSet2611.realRootCount_le_eulerEliminate_add_card J
    (ξ + sparsePart J ζ) n r hin hne hiJ
  rwa [eulerEliminate_sparse_drift] at h

theorem eulerEliminate_apply_of_mem (J : Finset ℕ) (ξ : ℕ → ℝ) {i : ℕ} (hi : i ∈ J) :
    KacLimitSet2611.kacEulerEliminate J ξ i = 0 := by
  have hp : (∏ j ∈ J, ((i : ℝ) - j)) = 0 := Finset.prod_eq_zero hi (sub_self _)
  simp only [KacLimitSet2611.kacEulerEliminate, hp, zero_mul]

/-- A polynomial with at most #J nonzero monomials has at most #J-1
distinct positive real roots. This is the sparse root bound used in B.16;
it does not assert the more refined sign-variation form of Descartes' rule. -/
theorem distinct_positive_roots_le_support_sub_one
    (J : Finset ℕ) (ξ : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hsupport : ∀ i ≤ n, i ∉ J → ξ i = 0) :
    KacLimitSet2611.realRootCount (KacLimitSet2611.kacPolynomial ξ n) (Ioc 0 r) ≤ J.card - 1 := by
  classical
  by_cases hP : KacLimitSet2611.kacPolynomial ξ n = 0
  · rw [hP, KacLimitSet2611.realRootCount_zero]
    exact Nat.zero_le _
  have hex : ∃ j, j ≤ n ∧ ξ j ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hP
    exact (KacLimitSet2611.kacPolynomial_eq_zero_iff ξ n).mpr hn
  obtain ⟨j, hjn, hξj⟩ := hex
  have hjJ : j ∈ J := by
    by_contra hj
    exact hξj (hsupport j hjn hj)
  let S := J.erase j
  let η := KacLimitSet2611.kacEulerEliminate S ξ
  have hjS : j ∉ S := Finset.notMem_erase _ _
  have hηj : η j ≠ 0 := by
    apply mul_ne_zero _ hξj
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply sub_ne_zero.mpr
    intro hji
    have hji' : j = i := by exact_mod_cast hji
    exact hjS (hji' ▸ hi)
  have hoff (i : ℕ) (hin : i ≤ n) (hij : i ≠ j) : η i = 0 := by
    by_cases hiJ : i ∈ J
    · exact eulerEliminate_apply_of_mem S ξ (Finset.mem_erase.mpr ⟨hij, hiJ⟩)
    · simp only [η, KacLimitSet2611.kacEulerEliminate, hsupport i hin hiJ, mul_zero]
  have hzero : KacLimitSet2611.realRootCount (KacLimitSet2611.kacPolynomial η n) (Ioc 0 r) = 0 := by
    apply KacLimitSet2611.realRootCount_eq_zero_of_no_roots
    intro x hx hroot
    have heval : KacLimitSet2611.kacEval η n x = η j * x ^ j := by
      unfold KacLimitSet2611.kacEval
      apply Finset.sum_eq_single j
      · intro i hi hij
        rw [hoff i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hij, zero_mul]
      · intro hj
        exact (hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).elim
    have hz : KacLimitSet2611.kacEval η n x = 0 :=
      (KacLimitSet2611.kacPolynomial_eval η n x).symm.trans hroot
    rw [heval] at hz
    exact (mul_ne_zero hηj (pow_ne_zero j hx.1.ne')) hz
  have hb := KacLimitSet2611.realRootCount_le_eulerEliminate_add_card S ξ n r hjn hξj hjS
  change _ ≤ KacLimitSet2611.realRootCount (KacLimitSet2611.kacPolynomial η n) (Ioc 0 r) + S.card at hb
  rw [hzero, zero_add] at hb
  simpa only [S, Finset.card_erase_of_mem hjJ] using hb

end KacFiniteMomentLimitSet
