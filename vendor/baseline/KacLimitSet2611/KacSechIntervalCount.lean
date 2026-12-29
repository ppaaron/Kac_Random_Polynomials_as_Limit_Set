import KacLimitSet2611.KacShortCellRootBound
import KacLimitSet2611.GaussianZeroSeriesBridge

/-! The normalized polynomial and its reciprocal-coordinate version count
the same distinct zeros through the strictly increasing tanh coordinate. -/
open Set

namespace KacLimitSet2611

private theorem image_kacSechEval_zeroSet
    (ξ : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    Real.tanh '' {t | t∈Icc a b ∧ kacSechEval ξ n t=0} =
      {t | t∈Icc (Real.tanh a) (Real.tanh b) ∧ kacEval ξ n t=0} := by
  ext t
  have hn (u : ℝ) : kacSechEval ξ n u=0 ↔ kacEval ξ n (Real.tanh u)=0 := by
    unfold kacSechEval
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.cosh_pos _).ne'),
      fun h => mul_eq_zero.mpr (Or.inr h)⟩
  constructor
  · rintro ⟨u,⟨hu,hz⟩,rfl⟩
    exact ⟨⟨real_tanh_strictMono.monotone hu.1,real_tanh_strictMono.monotone hu.2⟩,(hn u).mp hz⟩
  · rintro ⟨ht,hz⟩
    rw [←real_tanh_image_Icc] at ht
    obtain ⟨u,hu,rfl⟩ := ht
    exact ⟨u,⟨hu,(hn u).mpr hz⟩,rfl⟩

theorem kacSechEval_interval_zeroSet_finite {ξ : ℕ → ℝ} {n : ℕ}
    (hP : kacPolynomial ξ n≠0) (a b : ℝ) :
    {t | t∈Icc a b ∧ kacSechEval ξ n t=0}.Finite := by
  apply (Set.finite_image_iff real_tanh_strictMono.injective.injOn).mp
  rw [image_kacSechEval_zeroSet]
  exact (Polynomial.finite_setOf_isRoot hP).subset
    (fun t ht => (kacPolynomial_eval ξ n t).trans ht.2)

theorem ncard_kacSechEval_interval_eq_realRootCount {ξ : ℕ → ℝ} {n : ℕ}
    (hP : kacPolynomial ξ n≠0) (a b : ℝ) :
    {t | t∈Icc a b ∧ kacSechEval ξ n t=0}.ncard =
      realRootCount (kacPolynomial ξ n) (Icc (Real.tanh a) (Real.tanh b)) := by
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP,←image_kacSechEval_zeroSet,
    ncard_image_of_injective _ real_tanh_strictMono.injective]

end KacLimitSet2611
