import KacLimitSet2611.KacLogCoordinateJets
import Mathlib.LinearAlgebra.Vandermonde

/-! Column and row scaling reduce the sampled log-coordinate derivative
matrix to an ordinary Vandermonde matrix in every dimension. -/
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def kacLogJetBlock {d : ℕ} (t : ℝ) (q₀ : ℕ) (v : Fin d → ℕ)
    (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => kacLogDerivativeWeight t (q₀+i.val) (v j)/s i)

theorem kacLogJetBlock_eq_diagonal_vandermonde {d : ℕ} {t : ℝ} (ht : t≠0)
    (q₀ : ℕ) (v : Fin d → ℕ) (s : Fin d → ℝ) :
    kacLogJetBlock t q₀ v s =
      Matrix.diagonal (fun i : Fin d => (t⁻¹)^(q₀+i.val)/s i) *
        (Matrix.vandermonde (fun j => t*(v j:ℝ))).transpose *
        Matrix.diagonal (fun j => (t*(v j:ℝ))^q₀*Real.exp (-t*(v j:ℝ))) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,Matrix.vandermonde_apply,
    kacLogJetBlock,Matrix.of_apply,kacLogDerivativeWeight]
  have h : (t⁻¹)^(q₀+i.val)*(t*(v j:ℝ))^(q₀+i.val) = (v j:ℝ)^(q₀+i.val) := by
    rw [←mul_pow,←mul_assoc,inv_mul_cancel₀ ht,one_mul]
  calc
    _ = ((t⁻¹)^(q₀+i.val)*(t*(v j:ℝ))^(q₀+i.val))*Real.exp (-t*(v j:ℝ))/s i := by rw [h]
    _ = _ := by rw [pow_add]; ring

theorem kacLogJetBlock_det_ne_zero {d : ℕ} {t : ℝ} (ht : t≠0)
    (q₀ : ℕ) (v : Fin d → ℕ) (s : Fin d → ℝ)
    (hv : Function.Injective v) (hv₀ : ∀ j, v j≠0) (hs : ∀ i, s i≠0) :
    (kacLogJetBlock t q₀ v s).det≠0 := by
  rw [kacLogJetBlock_eq_diagonal_vandermonde ht,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_diagonal,Matrix.det_diagonal,Matrix.det_transpose]
  have h₁ : ∏ i : Fin d, (t⁻¹)^(q₀+i.val)/s i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (pow_ne_zero _ (inv_ne_zero ht)) (hs i))
  have h₂ : (Matrix.vandermonde (fun j : Fin d => t*(v j:ℝ))).det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j h
    have h' := mul_left_cancel₀ ht h
    exact hv (Nat.cast_injective h')
  have h₃ : ∏ j : Fin d, (t*(v j:ℝ))^q₀*Real.exp (-t*(v j:ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => mul_ne_zero
      (pow_ne_zero _ (mul_ne_zero ht (Nat.cast_ne_zero.mpr (hv₀ j)))) (Real.exp_ne_zero _))
  exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃

end KacLimitSet2611
