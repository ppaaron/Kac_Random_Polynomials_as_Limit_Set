import KacFiniteMomentLimitSet.GeometricMomentUniform
import Mathlib.Algebra.Polynomial.OfFn

set_option autoImplicit false

open Polynomial Finset Set Metric
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def polynomialCoefficientSquare (N : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ i : Fin N, P.coeff i.val ^ 2

theorem polynomialCoefficientSquare_positive {N : ℕ} {P : ℝ[X]}
    (hP : P ≠ 0) (hDegree : P.natDegree < N) : 0 < polynomialCoefficientSquare N P := by
  classical
  have hExists : ∃ i : Fin N, P.coeff i.val ≠ 0 := by
    by_contra! h
    apply hP
    ext n
    rw [coeff_zero]
    by_cases hn : n < N
    · exact h ⟨n, hn⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨i, hi⟩ := hExists
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

theorem polynomial_ofFn_coefficient_continuous (N n : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin N) => (ofFn N (fun i => v i)).coeff n) := by
  by_cases hn : n < N
  · simp_rw [ofFn_coeff_eq_val_of_lt _ hn]
    exact PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) ⟨n, hn⟩
  · simp_rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hn)]
    exact continuous_const

theorem polynomial_product_coefficient_continuous (N M n : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) =>
      (ofFn N (fun i => x.1 i) * ofFn M (fun j => x.2 j)).coeff n) := by
  simp only [coeff_mul]
  exact continuous_finset_sum _ (fun a _ =>
    ((polynomial_ofFn_coefficient_continuous N a.1).comp continuous_fst).mul
      ((polynomial_ofFn_coefficient_continuous M a.2).comp continuous_snd))

theorem polynomial_product_square_continuous (N M L : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) =>
      polynomialCoefficientSquare L (ofFn N (fun i => x.1 i) * ofFn M (fun j => x.2 j))) := by
  exact continuous_finset_sum _ (fun i _ => (polynomial_product_coefficient_continuous N M i.val).pow 2)

theorem polynomialCoefficientSquare_smul (N : ℕ) (c : ℝ) (P : ℝ[X]) :
    polynomialCoefficientSquare N (c • P) = c ^ 2 * polynomialCoefficientSquare N P := by
  simp only [polynomialCoefficientSquare, coeff_smul, smul_eq_mul, mul_pow, mul_sum]

theorem polynomial_product_square_unit_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin (k + 1)), ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖v‖ = 1 → ‖w‖ = 1 →
      c ≤ polynomialCoefficientSquare (k + 2)
        (ofFn (k + 1) (fun i => v i) * ofFn 2 (fun j => w j)) := by
  let K : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 2)) := sphere 0 1 ×ˢ sphere 0 1
  have hCompact : IsCompact K := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hPositive : ∀ x ∈ K, 0 < polynomialCoefficientSquare (k + 2)
      (ofFn (k + 1) (fun i => x.1 i) * ofFn 2 (fun j => x.2 j)) := by
    intro x hx
    have hv : (fun i => x.1 i) ≠ 0 := by
      intro h
      have hz : x.1 = 0 := by ext i; exact congrFun h i
      simpa [hz, mem_sphere] using hx.1
    have hw : (fun i => x.2 i) ≠ 0 := by
      intro h
      have hz : x.2 = 0 := by ext i; exact congrFun h i
      simpa [hz, mem_sphere] using hx.2
    have hp : ofFn (k + 1) (fun i => x.1 i) ≠ 0 := by
      intro h; apply hv; exact (injective_ofFn _).eq_iff.mp (by simpa only [map_zero] using h)
    have hq : ofFn 2 (fun j => x.2 j) ≠ 0 := by
      intro h; apply hw; exact (injective_ofFn _).eq_iff.mp (by simpa only [map_zero] using h)
    apply polynomialCoefficientSquare_positive (mul_ne_zero hp hq)
    have h₁ := ofFn_natDegree_lt (by omega : 1 ≤ k + 1) (fun i => x.1 i)
    have h₂ := ofFn_natDegree_lt (by omega : 1 ≤ 2) (fun j => x.2 j)
    have h₃ := natDegree_mul_le (p := ofFn (k + 1) (fun i => x.1 i)) (q := ofFn 2 (fun j => x.2 j))
    omega
  obtain ⟨c, hc, hLower⟩ := hCompact.exists_forall_le'
    (polynomial_product_square_continuous (k + 1) 2 (k + 2)).continuousOn hPositive
  refine ⟨c, hc, ?_⟩
  intro v w hv hw
  apply hLower (v, w)
  exact ⟨by simpa only [mem_sphere, dist_zero_right] using hv,
    by simpa only [mem_sphere, dist_zero_right] using hw⟩

theorem polynomial_product_square_lower (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P Q : ℝ[X], P.natDegree ≤ k → Q.natDegree ≤ 1 →
      c * polynomialCoefficientSquare (k + 1) P * polynomialCoefficientSquare 2 Q ≤
        polynomialCoefficientSquare (k + 2) (P * Q) := by
  obtain ⟨c, hc, hUnit⟩ := polynomial_product_square_unit_lower k
  refine ⟨c, hc, ?_⟩
  intro P Q hP hQ
  let v : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun i => P.coeff i.val)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => Q.coeff i.val)
  have hPv : ofFn (k + 1) (fun i => v i) = P := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)
  have hQw : ofFn 2 (fun i => w i) = Q := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)
  have hNormP : ‖v‖ ^ 2 = polynomialCoefficientSquare (k + 1) P := EuclideanSpace.real_norm_sq_eq v
  have hNormQ : ‖w‖ ^ 2 = polynomialCoefficientSquare 2 Q := EuclideanSpace.real_norm_sq_eq w
  by_cases hv : v = 0
  · rw [← hNormP, hv, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hw : w = 0
  · rw [← hNormQ, hw, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v₁ : EuclideanSpace ℝ (Fin (k + 1)) := ‖v‖⁻¹ • v
  let w₁ : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
  have hnv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
  have hnw₁ : ‖w₁‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hnw, inv_mul_cancel₀ hnw.ne']
  have hPv₁ : ofFn (k + 1) (fun i => v₁ i) = ‖v‖⁻¹ • P := by
    change ofFn (k + 1) (‖v‖⁻¹ • (fun i => v i)) = _
    rw [map_smul, hPv]
  have hQw₁ : ofFn 2 (fun i => w₁ i) = ‖w‖⁻¹ • Q := by
    change ofFn 2 (‖w‖⁻¹ • (fun i => w i)) = _
    rw [map_smul, hQw]
  have h := hUnit v₁ w₁ hnv₁ hnw₁
  rw [hPv₁, hQw₁, smul_mul_assoc, mul_smul_comm, smul_smul,
    polynomialCoefficientSquare_smul] at h
  have hCancel : (‖v‖ ^ 2 * ‖w‖ ^ 2) *
      ((‖v‖⁻¹ * ‖w‖⁻¹) ^ 2 * polynomialCoefficientSquare (k + 2) (P * Q)) =
        polynomialCoefficientSquare (k + 2) (P * Q) := by field_simp
  have hMul := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖))
  rw [hCancel] at hMul
  rw [← hNormP, ← hNormQ]
  nlinarith only [hMul]

end KacFiniteMomentLimitSet
