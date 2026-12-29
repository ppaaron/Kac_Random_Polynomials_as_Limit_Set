import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Vandermonde

/-! A Gaussian observation covariance dominates the covariance of the
observation after orthogonal projection onto coefficient block sums. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

theorem det_one_add_posSemidef_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : 1 ≤ (1+A).det := by
  let h := hA.isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let D := diagonal h.eigenvalues
  have hU : U*U.transpose=1 := by
    rw [←conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hS : A=U*D*U.transpose := by
    have hh := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at hh
    exact hh
  have hsum : 1+A=U*(1+D)*U.transpose := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hU,←hS]
  have hdetU : U.det*U.transpose.det=1 := by rw [←det_mul,hU,det_one]
  have hdiag : (1+D).det=∏ i, (1+h.eigenvalues i) := by
    unfold D
    rw [←diagonal_one,diagonal_add,det_diagonal]
  rw [hsum,det_mul,det_mul,show U.det*(1+D).det*U.transpose.det =
    (U.det*U.transpose.det)*(1+D).det by ring,hdetU,one_mul,hdiag]
  exact Finset.one_le_prod (fun i _ => le_add_of_nonneg_right (hA.eigenvalues_nonneg i))

theorem det_ge_square_of_gram_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S V : Matrix ι ι ℝ) (hS : S.PosSemidef) (hDiff : (S-V*V.transpose).PosSemidef) :
    V.det^2 ≤ S.det := by
  by_cases hv : V.det=0
  · rw [hv,zero_pow (by norm_num : (2:ℕ)≠0)]
    exact hS.det_nonneg
  have hv' : IsUnit V.det := isUnit_iff_ne_zero.mpr hv
  let I := V⁻¹
  have hL : I*V=1 := V.nonsing_inv_mul hv'
  have hR : V*I=1 := V.mul_nonsing_inv hv'
  let B := I*(S-V*V.transpose)*I.transpose
  have hB : B.PosSemidef := by
    have h := hDiff.conjTranspose_mul_mul_same I.transpose
    simpa only [conjTranspose_eq_transpose_of_trivial,transpose_transpose] using h
  have he : 1+B=I*S*I.transpose := by
    have hprod : I*(V*V.transpose)*I.transpose=(I*V)*(I*V).transpose := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    simp only [B,Matrix.mul_sub,Matrix.sub_mul,hprod,hL,transpose_one,Matrix.one_mul]
    abel
  have hrec : S=V*(1+B)*V.transpose := by
    rw [he]
    calc
      _ = (V*I)*S*(V*I).transpose := by rw [hR,transpose_one,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hrec,det_mul,det_mul,det_transpose,
    show V.det*(1+B).det*V.det=V.det^2*(1+B).det by ring]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (det_one_add_posSemidef_ge_one B hB)
    (sq_nonneg V.det)

theorem gram_projection_difference_posSemidef {ι κ τ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (A : Matrix ι κ ℝ) (W : Matrix κ τ ℝ) (hW : W.transpose*W=1) :
    (A*A.transpose-(A*W)*(A*W).transpose).PosSemidef := by
  let P := W*W.transpose
  let Q := 1-P
  have ht : P.transpose=P := by simp only [P,transpose_mul,transpose_transpose]
  have hp : P*P=P := by
    calc
      _ = W*(W.transpose*W)*W.transpose := by simp only [P,Matrix.mul_assoc]
      _ = _ := by rw [hW,Matrix.mul_one]
  have hQ : Q*Q.transpose=Q := by
    have htQ : Q.transpose=Q := by simp only [Q,transpose_sub,transpose_one,ht]
    rw [htQ]
    simp only [Q,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,hp]
    abel
  have h := posSemidef_self_mul_conjTranspose (A*Q)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have he : (A*Q)*(A*Q).transpose = A*A.transpose-(A*W)*(A*W).transpose := by
    calc
      _ = A*(Q*Q.transpose)*A.transpose := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hQ]
        simp only [Q,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,transpose_mul,P,Matrix.mul_assoc]
  rwa [he] at h

theorem abs_det_scaled_vandermonde_ge {m : ℕ} (a z : Fin m → ℝ) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (ha : ∀ i, c≤|a i|) (hz : ∀ i j, i<j → d≤|z j-z i|) :
    c^m*d^(m*m) ≤ |(diagonal a * Matrix.vandermonde z).det| := by
  rw [det_mul,det_diagonal,det_vandermonde,abs_mul,Finset.abs_prod,Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  have h₁ : c^m≤∏ i, |a i| := by
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (f := fun _ => c)
      (fun _ _ => hc) (fun i _ => ha i)
  have h₂ : d^(m*m)≤∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |z j-z i| := by
    have hb (i : Fin m) : d^m≤∏ j ∈ Finset.Ioi i, |z j-z i| := by
      have hn : (Finset.Ioi i).card≤m := by simpa using Finset.card_le_univ (Finset.Ioi i)
      apply (pow_le_pow_of_le_one hd hd₁ hn).trans
      simpa only [Finset.prod_const] using Finset.prod_le_prod
        (fun _ _ => hd) (fun j hj => hz i j (Finset.mem_Ioi.mp hj))
    rw [pow_mul]
    simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (f := fun _ => d^m)
      (fun _ _ => pow_nonneg hd _) (fun i _ => hb i)
  exact mul_le_mul h₁ h₂ (pow_nonneg hd _) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))

end KacLimitSet2611
