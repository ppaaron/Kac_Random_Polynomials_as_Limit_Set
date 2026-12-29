import KacLimitSet2611.MatrixPfaffianLaplace

/-! Enumerating consecutive pairs and adding one prescribed pair to a skew
matrix. Permuting whole pairs preserves the Pfaffian. -/

open Matrix
open scoped BigOperators

namespace KacLimitSet2611

theorem matrixPfaffian_submatrix_evenPerm {k : ℕ}
    (A : Matrix (Fin (2*k)) (Fin (2*k)) ℝ) (hA : A.transpose = -A)
    (σ : Equiv.Perm (Fin (2*k))) (hσ : σ.sign = 1) :
    matrixPfaffian (A.submatrix σ σ) = matrixPfaffian A := by
  let e := Pi.basisFun ℝ (Fin (2*k))
  have h := pfaffianForm_congr_of_entries _ _
    (matrix_toBilin_diag_eq_zero_of_skew _ (matrix_submatrix_skew hA σ))
    (matrix_toBilin_diag_eq_zero_of_skew A hA) k e (e ∘ σ)
    (fun i j => by simp only [Function.comp_apply, e, Pi.basisFun_apply, Matrix.toBilin'_single,
      Matrix.submatrix_apply])
  change matrixPfaffian (A.submatrix σ σ) = _ at h
  rw [h, AlternatingMap.map_perm, hσ, one_smul]
  rfl

def pfaffianPairEquiv (k : ℕ) : (Fin k × Fin 2) ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

theorem pfaffianPairEquiv_val {k : ℕ} (i : Fin k) (j : Fin 2) :
    (pfaffianPairEquiv k (i,j)).val = j.val+2*i.val := rfl

def pfaffianPairEnumeration {ι : Type*} {k : ℕ} (e : Fin k ≃ ι) :
    Fin (2*k) ≃ (ι × Fin 2) :=
  (pfaffianPairEquiv k).symm.trans (e.prodCongr (Equiv.refl _))

noncomputable def pairedMatrixPfaffianWith {ι : Type*} {k : ℕ} (e : Fin k ≃ ι)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) : ℝ :=
  matrixPfaffian (A.submatrix (pfaffianPairEnumeration e) (pfaffianPairEnumeration e))

theorem pairedMatrixPfaffianWith_change {ι : Type*} {k : ℕ} (e f : Fin k ≃ ι)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) :
    pairedMatrixPfaffianWith e A = pairedMatrixPfaffianWith f A := by
  let τ : Equiv.Perm (Fin k × Fin 2) := Equiv.prodCongrLeft (fun _ => f.trans e.symm)
  let σ := (pfaffianPairEquiv k).permCongr τ
  have hσ : σ.sign = 1 := by
    simp only [σ, Equiv.Perm.sign_permCongr, τ, Equiv.Perm.sign_prodCongrLeft,
      Fin.prod_univ_two]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (f.trans e.symm)) with h | h <;> simp [h]
  have he (i : Fin (2*k)) : pfaffianPairEnumeration e (σ i) = pfaffianPairEnumeration f i := by
    obtain ⟨x,rfl⟩ := (pfaffianPairEquiv k).surjective i
    rcases x with ⟨a,b⟩
    simp [σ, τ, pfaffianPairEnumeration, Equiv.prodCongrLeft_apply]
  have h := matrixPfaffian_submatrix_evenPerm _ (matrix_submatrix_skew hA (pfaffianPairEnumeration e)) σ hσ
  rw [submatrix_submatrix] at h
  simp only [Function.comp_def, he] at h
  exact h.symm

theorem matrixPfaffian_add_pair_of_first_row {k : ℕ}
    (A B : Matrix (Fin (2*(k+1))) (Fin (2*(k+1))) ℝ)
    (hA : A.transpose = -A) (hB : B.transpose = -B) (c : ℝ)
    (hentry : ∀ i : Fin (2*k+1), B 0 i.succ = A 0 i.succ + if i = 0 then c else 0)
    (hminor : ∀ i : Fin (2*k+1),
      B.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i) =
        A.submatrix (pfaffianMinorIndex i) (pfaffianMinorIndex i)) :
    matrixPfaffian B = matrixPfaffian A + c *
      matrixPfaffian (A.submatrix (pfaffianMinorIndex (0 : Fin (2*k+1))) (pfaffianMinorIndex 0)) := by
  rw [matrixPfaffian_laplace B hB, matrixPfaffian_laplace A hA]
  simp_rw [hentry, hminor, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin (2*k+1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

end KacLimitSet2611
