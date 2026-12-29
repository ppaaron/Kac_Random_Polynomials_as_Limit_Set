import KacLimitSet2611.KacLogJetVandermonde
import KacFiniteMomentLimitSet.SeparatedLagrangeBound

/-! The transpose of the derivative block evaluates a polynomial on the
affine grid. Its row-scaled coordinates are controlled by those evaluations. -/
open Finset Polynomial Matrix KacLimitSet2611
open scoped BigOperators Matrix

namespace KacFiniteMomentLimitSet

theorem abs_logJetBlock_rowFactor_mul_le_of_separated_transpose_bound
    {d : ℕ} {t : ℝ} (ht : t≠0)
    (q₀ : ℕ) (v : Fin d → ℕ) (s u : Fin d → ℝ)
    {step R D C₀ : ℝ} (hstep : 0 < step) (hD : 0 ≤ D) (hC : 0 < C₀)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |t * (v i : ℝ) - t * (v j : ℝ)|)
    (hnode : ∀ j : Fin d, |t * (v j : ℝ)| ≤ R)
    (hcol : ∀ j, C₀ ≤ (t*(v j:ℝ))^q₀*Real.exp (-t*(v j:ℝ)))
    (hbound : ∀ j, |((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j| ≤ D)
    (i : Fin d) :
    |((t⁻¹)^(q₀+i.val)/s i)*u i| ≤
      (D/C₀)*(2:ℝ)^(d-1)*((d-1).choose i.val:ℝ)*R^(d-1-i.val) /
        (step^(d-1)*((d-1).factorial:ℝ)) := by
  let z (j : Fin d) := t*(v j:ℝ)
  let r (i : Fin d) := (t⁻¹)^(q₀+i.val)/s i
  let c (j : Fin d) := (t*(v j:ℝ))^q₀*Real.exp (-t*(v j:ℝ))
  let P : ℝ[X] := ∑ i : Fin d, monomial i.val (r i*u i)
  have hdeg : P.degree < d := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    simp only [P,Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [Polynomial.coeff_monomial]
    exact if_neg (Nat.ne_of_lt (k.isLt.trans_le hj))
  have hcoeff : P.coeff i.val=r i*u i := by
    simp only [P,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj
      exact if_neg (fun h => hj (Fin.ext h))
    · simp
  have heval (j : Fin d) :
      ((kacLogJetBlock t q₀ v s).transpose *ᵥ u) j=c j*P.eval (z j) := by
    rw [kacLogJetBlock_eq_diagonal_vandermonde ht]
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.vandermonde_apply,P,Polynomial.eval_finset_sum,Polynomial.eval_monomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (r k*(z j)^k.val*c j)*u k=c j*((r k*u k)*(z j)^k.val)
    ring
  have hval (j : Fin d) : |P.eval (t * (v j : ℝ))| ≤ D/C₀ := by
    have h := hbound j
    rw [heval,abs_mul,abs_of_pos (hC.trans_le (hcol j))] at h
    apply (le_div_iff₀ hC).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)).trans h
  simpa only [hcoeff,r] using abs_coeff_le_of_separated_samples (fun j => t * (v j : ℝ)) hstep hSep hnode
    (div_nonneg hD hC.le) hdeg hval i.isLt

end KacFiniteMomentLimitSet
