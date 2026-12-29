import KacFiniteMomentLimitSet.SparseBoundaryPolynomial
import KacFiniteMomentLimitSet.SparseTanhProfile
import KacFiniteMomentLimitSet.CompactBandComponents

set_option autoImplicit false

/-! Uniform finite bounds for the two boundary levels of a signed sparse
profile. Squaring the level equation preserves cancellations in the sum. -/

open Set Polynomial
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def sparseProfileLevel {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (A : ℝ) : Set ℝ :=
  {u | 1 ≤ u ∧ |sparseTanhProfile c n u| = A}

theorem sparseProfileLevel_mapsTo_roots {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) {A : ℝ} :
    MapsTo Real.tanh (sparseProfileLevel c n A)
      {y | y ∈ Ioc 0 1 ∧ (sparseBoundaryPolynomial c n (A ^ 2)).IsRoot y} := by
  intro u hu
  have ht : 0 < Real.tanh u := tanh_positive_of_positive (zero_lt_one.trans_le hu.1)
  refine ⟨⟨ht, (Real.tanh_lt_one u).le⟩, ?_⟩
  change (sparseBoundaryPolynomial c n (A ^ 2)).eval (Real.tanh u) = 0
  have hAbs := congrArg (fun z : ℝ => z ^ 2) hu.2
  change |sparseTanhProfile c n u| ^ 2 = A ^ 2 at hAbs
  rw [sq_abs] at hAbs
  have hSech := KacLimitSet2611.tanh_sq_add_sech_sq u
  simp only [sparseBoundaryPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  change ((Real.cosh u)⁻¹ * (sparsePolynomial c n).eval (Real.tanh u)) ^ 2 = A ^ 2 at hAbs
  rw [show 1 - Real.tanh u ^ 2 = ((Real.cosh u)⁻¹) ^ 2 by linarith, ← mul_pow, hAbs, sub_self]

theorem sparseProfileLevel_finite_bound {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) {A : ℝ} (hA : 0 < A) :
    (sparseProfileLevel c n A).Finite ∧ (sparseProfileLevel c n A).ncard ≤ 2 * k ^ 2 := by
  let P := sparseBoundaryPolynomial c n (A ^ 2)
  let R := {y | y ∈ Ioc (0 : ℝ) 1 ∧ P.IsRoot y}
  have hP : P ≠ 0 := sparseBoundaryPolynomial_ne_zero c n (sq_pos_of_pos hA)
  have hR : R.Finite := (Polynomial.finite_setOf_isRoot hP).subset (fun _ hy => hy.2)
  have hMap : MapsTo Real.tanh (sparseProfileLevel c n A) R := sparseProfileLevel_mapsTo_roots c n
  have hFinite : (sparseProfileLevel c n A).Finite :=
    (Set.finite_image_iff KacLimitSet2611.real_tanh_strictMono.injective.injOn).mp
      (hR.subset (Set.image_subset_iff.mpr hMap))
  have hCard := Set.ncard_le_ncard_of_injOn Real.tanh hMap
    KacLimitSet2611.real_tanh_strictMono.injective.injOn hR
  have hRoots : R.ncard ≤ 2 * k ^ 2 := by
    rw [← KacLimitSet2611.realRootCount_eq_ncard_isRoot hP]
    exact sparseBoundaryPolynomial_positive_roots c n (A ^ 2) 1
  exact ⟨hFinite, hCard.trans hRoots⟩

theorem sparse_band_boundary_finite_bound {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) (r : ℝ) :
    (bandBoundaryLabels (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r)).Finite ∧
      (bandBoundaryLabels (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r)).ncard ≤
        4 * k ^ 2 + 1 := by
  have hL := sparseProfileLevel_finite_bound c n (Real.exp_pos (-r))
  have hH := sparseProfileLevel_finite_bound c n (Real.exp_pos r)
  have hEq : bandBoundaryLabels (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r) =
      {1} ∪ (sparseProfileLevel c n (Real.exp (-r)) ∪ sparseProfileLevel c n (Real.exp r)) := by
    ext u
    simp only [bandBoundaryLabels, sparseProfileLevel, mem_union, mem_singleton_iff, mem_setOf_eq]
    tauto
  rw [hEq]
  refine ⟨(finite_singleton 1).union (hL.1.union hH.1), ?_⟩
  have hBound := Set.ncard_union_le ({1} : Set ℝ)
    (sparseProfileLevel c n (Real.exp (-r)) ∪ sparseProfileLevel c n (Real.exp r))
  rw [Set.ncard_singleton] at hBound
  have hUnion := Set.ncard_union_le (sparseProfileLevel c n (Real.exp (-r))) (sparseProfileLevel c n (Real.exp r))
  omega

end KacFiniteMomentLimitSet
