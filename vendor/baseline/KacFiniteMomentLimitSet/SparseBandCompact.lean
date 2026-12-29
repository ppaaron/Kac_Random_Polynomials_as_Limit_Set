import KacFiniteMomentLimitSet.SparseLevelSets
import KacLimitSet2611.PressureKernel

set_option autoImplicit false

/-! The sparse transition band is compact even when its coefficients and
exponents have no a priori bounds. Its location may depend on the drift. -/

open Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def sparseProfileMass {k : ℕ} (c : Fin k → ℝ) : ℝ := 1 + ∑ i, |c i|

theorem sparseProfileMass_pos {k : ℕ} (c : Fin k → ℝ) : 0 < sparseProfileMass c := by
  unfold sparseProfileMass
  positivity

theorem sparsePolynomial_eval_tanh_bound {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (u : ℝ) :
    |(sparsePolynomial c n).eval (Real.tanh u)| ≤ sparseProfileMass c := by
  rw [sparsePolynomial_eval]
  calc
    _ ≤ ∑ i, |c i * Real.tanh u ^ n i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one u).le)
    _ ≤ sparseProfileMass c := by unfold sparseProfileMass; linarith

theorem sparseTanhProfile_exponential_bound {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ)
    {u : ℝ} (hu : 1 ≤ u) :
    |sparseTanhProfile c n u| ≤ 2 * sparseProfileMass c * Real.exp (-u) := by
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hSech := KacLimitSet2611.inv_cosh_le_exp_abs u
  rw [abs_of_nonneg hu₀] at hSech
  rw [sparseTanhProfile, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos u))]
  calc
    _ ≤ (2 * Real.exp (-u)) * sparseProfileMass c :=
      mul_le_mul hSech (sparsePolynomial_eval_tanh_bound c n u) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem sparse_band_isCompact {k : ℕ} (c : Fin k → ℝ) (n : Fin k → ℕ) (r : ℝ) :
    IsCompact (closedRealBand (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r)) := by
  have hf := (sparseTanhProfile_continuous c n).abs
  have hClosed : IsClosed (closedRealBand (fun u => |sparseTanhProfile c n u|)
      1 (Real.exp (-r)) (Real.exp r)) :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const))
  apply isCompact_Icc.of_isClosed_subset hClosed
    (show closedRealBand (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r) ⊆
      Icc 1 (Real.log (2 * sparseProfileMass c) + r) from ?_)
  intro u hu
  refine ⟨hu.1, ?_⟩
  have hB := hu.2.1.trans (sparseTanhProfile_exponential_bound c n hu.1)
  have hLog := Real.log_le_log (Real.exp_pos (-r)) hB
  rw [Real.log_exp, Real.log_mul (mul_pos (by norm_num) (sparseProfileMass_pos c)).ne'
    (Real.exp_pos _).ne', Real.log_exp] at hLog
  linarith

theorem sparse_band_components_finite_bound {k : ℕ}
    (c : Fin k → ℝ) (n : Fin k → ℕ) (r : ℝ) :
    (KacLimitSet2611.connectedComponentsOfSet
      (closedRealBand (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r))).Finite ∧
    (KacLimitSet2611.connectedComponentsOfSet
      (closedRealBand (fun u => |sparseTanhProfile c n u|) 1 (Real.exp (-r)) (Real.exp r))).ncard ≤
        4 * k ^ 2 + 1 := by
  have hBoundary := sparse_band_boundary_finite_bound c n r
  have h := compact_band_components_finite_bound (sparseTanhProfile_continuous c n).abs
    (sparse_band_isCompact c n r) hBoundary.1
  exact ⟨h.1, h.2.trans hBoundary.2⟩

end KacFiniteMomentLimitSet
