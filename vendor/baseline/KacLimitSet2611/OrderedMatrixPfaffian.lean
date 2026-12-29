import KacLimitSet2611.MatrixPfaffian
import KacLimitSet2611.OrderedPfaffian

/-! Agreement between the first-row recursion on ordered lists and the
alternating form on even-dimensional matrices. -/

open Fin
open scoped BigOperators

namespace KacLimitSet2611

private theorem removeNth_tail_succ {α : Type*} {m : ℕ} (f : Fin (m+2) → α)
    (i : Fin (m+1)) :
    i.removeNth (Fin.tail f) = Fin.tail (i.succ.removeNth f) := by
  funext j
  simp [Fin.removeNth_apply, Fin.tail, Fin.succ_succAbove_succ]

theorem eraseIdx_ofFn_eq_ofFn_removeNth {α : Type*} {m : ℕ} (f : Fin (m+1) → α)
    (i : Fin (m+1)) :
    (List.ofFn f).eraseIdx i.val = List.ofFn (i.removeNth f) := by
  induction m with
  | zero =>
      have hi : i = 0 := Fin.eq_of_val_eq (by have := i.isLt; omega)
      subst i
      simp [List.ofFn_succ]
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.removeNth_zero, List.ofFn_succ]
        rfl
      · rw [List.ofFn_succ, Fin.val_succ, List.eraseIdx_cons_succ]
        change f 0 :: (List.ofFn (Fin.tail f)).eraseIdx j.val = _
        rw [ih (Fin.tail f) j, List.ofFn_succ]
        change f 0 :: List.ofFn (j.removeNth (Fin.tail f)) =
          j.succ.removeNth f 0 :: List.ofFn (Fin.tail (j.succ.removeNth f))
        rw [← removeNth_tail_succ]
        congr 1

theorem pfaffianForm_eq_orderedPfaffian_ofFn {α V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x, B x x = 0) (K : α → α → ℝ) (k : ℕ)
    (v : Fin (2*k) → V) (w : Fin (2*k) → α)
    (h : ∀ i j, i < j → B (v i) (v j) = K (w i) (w j)) :
    pfaffianForm B k v = orderedPfaffian K (List.ofFn w) := by
  induction k with
  | zero => simpa only [List.ofFn_zero, orderedPfaffian_nil] using (pfaffianForm_zero B v)
  | succ k ih =>
      have hv : Matrix.vecCons (v 0) (Fin.tail v) = v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
      conv_lhs => rw [← hv, pfaffianForm_vecCons _ hB]
      rw [List.ofFn_succ, orderedPfaffian_cons]
      let e : Fin (List.ofFn (Fin.tail w)).length ≃ Fin (2*k+1) := finCongr List.length_ofFn
      apply Fintype.sum_equiv e.symm
      intro i
      have hget : (List.ofFn (Fin.tail w)).get (e.symm i) = w i.succ := by
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        rfl
      have hval : (e.symm i).val = i.val := rfl
      change _ = (-1 : ℝ)^(e.symm i).val * K (w 0) ((List.ofFn (Fin.tail w)).get (e.symm i)) *
        orderedPfaffian K ((List.ofFn (Fin.tail w)).eraseIdx (e.symm i).val)
      rw [hget, hval, eraseIdx_ofFn_eq_ofFn_removeNth]
      rw [show B (v 0) (Fin.tail v i) = K (w 0) (w i.succ) from h 0 i.succ (Fin.succ_pos _)]
      congr 1
      apply ih _ _
      intro j l hjl
      apply h
      exact Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove i hjl)

theorem matrixPfaffian_eq_orderedPfaffian_ofFn {α : Type*} {k : ℕ}
    (A : Matrix (Fin (2*k)) (Fin (2*k)) ℝ) (hA : A.transpose = -A)
    (K : α → α → ℝ) (w : Fin (2*k) → α) (h : ∀ i j, i < j → A i j = K (w i) (w j)) :
    matrixPfaffian A = orderedPfaffian K (List.ofFn w) := by
  unfold matrixPfaffian
  apply pfaffianForm_eq_orderedPfaffian_ofFn _ (matrix_toBilin_diag_eq_zero_of_skew A hA)
  intro i j hij
  simpa only [Pi.basisFun_apply, Matrix.toBilin'_single] using h i j hij

end KacLimitSet2611
