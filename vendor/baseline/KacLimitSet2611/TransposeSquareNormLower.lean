import Mathlib

/-! A square-norm lower bound for an invertible matrix transpose is also
a lower bound for the matrix. -/
open Matrix
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem sqNorm_lower_of_transpose_lower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det≠0) {s : ℝ}
    (h : ∀ u : Fin d → ℝ, s^2*(∑ j : Fin d,(u j)^2) ≤
      ∑ j : Fin d,((A.transpose *ᵥ u) j)^2) (z : Fin d → ℝ) :
    s^2*(∑ j : Fin d,(z j)^2) ≤ ∑ j : Fin d,((A *ᵥ z) j)^2 := by
  let u := (A.transpose)⁻¹ *ᵥ z
  have hu : A.transpose *ᵥ u=z := by
    have hA' : A.transpose.det≠0 := by simpa only [Matrix.det_transpose] using hA
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA'),Matrix.one_mulVec]
  let Z := ∑ i : Fin d,(z i)^2
  let U := ∑ i : Fin d,(u i)^2
  let V := ∑ i : Fin d,((A *ᵥ z) i)^2
  have h₀ : 0≤Z := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hV : 0≤V := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases hZ : Z=0
  · change s^2*Z≤V
    rw [hZ,mul_zero]
    exact hV
  have hzP : 0 < Z := lt_of_le_of_ne h₀ (Ne.symm hZ)
  have hDot : (∑ i : Fin d,u i*((A *ᵥ z) i))=Z := by
    change (u ⬝ᵥ (A *ᵥ z))=∑ i : Fin d,(z i)^2
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hu]
    simp only [dotProduct,pow_two]
  have hCS : Z^2 ≤ U*V := by
    simpa only [hDot,U,V] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      u (A *ᵥ z)
  have h₁ : s^2*U≤Z := by simpa only [hu] using h u
  have hb : s^2*Z^2≤Z*V := by
    calc
      _ ≤ s^2*(U*V) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = (s^2*U)*V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hV
  apply (mul_le_mul_iff_left₀ hzP).mp
  change (s^2*Z)*Z ≤ V*Z
  simpa only [mul_comm V Z,←mul_assoc,pow_two] using hb

end KacLimitSet2611
