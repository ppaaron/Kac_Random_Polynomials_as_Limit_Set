import Mathlib

/-! Alternating Pfaffian forms and their first-row expansion. The two successive
alternatizations build a multilinear alternating form. Symmetry cancels the
terms with a repeated first argument, giving the usual expansion with no scalar
factor. -/

open Fin Function
open scoped BigOperators

namespace KacLimitSet2611

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def pfaffianContract {m : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (P : V [⋀^Fin m]→ₗ[ℝ] ℝ) : V →ₗ[ℝ] V [⋀^Fin (m+1)]→ₗ[ℝ] ℝ where
  toFun x := AlternatingMap.alternatizeUncurryFin ((B x).smulRight P)
  map_add' x y := by
    have h : (B (x+y)).smulRight P = (B x).smulRight P + (B y).smulRight P := by
      apply LinearMap.ext
      intro z
      simp [LinearMap.smulRight_apply, add_smul]
    rw [h, AlternatingMap.alternatizeUncurryFin_add]
  map_smul' c x := by
    have h : (B (c • x)).smulRight P = c • (B x).smulRight P := by
      apply LinearMap.ext
      intro z
      simp [LinearMap.smulRight_apply, smul_smul]
    rw [h, AlternatingMap.alternatizeUncurryFin_smul, RingHom.id_apply]

private theorem pfaffianContract_apply {m : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (P : V [⋀^Fin m]→ₗ[ℝ] ℝ) (x : V) (v : Fin (m+1) → V) :
    pfaffianContract B P x v =
      ∑ i : Fin (m+1), (-1 : ℝ)^i.val * B x (v i) * P (i.removeNth v) := by
  change AlternatingMap.alternatizeUncurryFin ((B x).smulRight P) v = _
  simp only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.smulRight_apply,
    AlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, mul_assoc]

noncomputable def pfaffianForm (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (k : ℕ) → V [⋀^Fin (2*k)]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1
  | k+1 => ((2*k+2 : ℕ) : ℝ)⁻¹ •
      AlternatingMap.alternatizeUncurryFin (pfaffianContract B (pfaffianForm B k))

@[simp] theorem pfaffianForm_zero (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : Fin 0 → V) :
    pfaffianForm B 0 v = 1 := rfl

private theorem fin_removeNth_succ_vecCons {α : Type*} {m : ℕ} (i : Fin (m+1)) (x : α)
    (v : Fin (m+1) → α) :
    i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

private theorem pfaffianContract_vecCons {m : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (P : V [⋀^Fin (m+1)]→ₗ[ℝ] ℝ) (x y : V) (v : Fin (m+1) → V) :
    pfaffianContract B P x (Matrix.vecCons y v) =
      B x y * P v -
        ∑ i : Fin (m+1), (-1 : ℝ)^i.val * B x (v i) * P (Matrix.vecCons y (i.removeNth v)) := by
  rw [pfaffianContract_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Matrix.cons_val_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
    fin_removeNth_succ_vecCons, sub_eq_add_neg]
  rfl

private theorem pfaffianContract_repeated_sum {m : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (P : V [⋀^Fin m]→ₗ[ℝ] ℝ) (x : V) (v : Fin (m+2) → V) :
    (∑ i : Fin (m+2), (-1 : ℝ)^i.val * B x (v i) *
      pfaffianContract B P x (i.removeNth v)) = 0 := by
  let f : V →ₗ[ℝ] V →ₗ[ℝ] V [⋀^Fin m]→ₗ[ℝ] ℝ :=
    (B x).smulRight ((B x).smulRight P)
  have hsymm (y z : V) : f y z = f z y := by
    simp [f, LinearMap.smulRight_apply, smul_smul, mul_comm]
  have hg (y : V) : AlternatingMap.alternatizeUncurryFin (f y) =
      B x y • pfaffianContract B P x := by
    change AlternatingMap.alternatizeUncurryFin (B x y • (B x).smulRight P) = _
    rw [AlternatingMap.alternatizeUncurryFin_smul]
    rfl
  have hz := congrArg (fun g : V [⋀^Fin (m+2)]→ₗ[ℝ] ℝ => g v)
    (AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hsymm)
  simpa only [AlternatingMap.alternatizeUncurryFin_apply, LinearMap.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, hg, AlternatingMap.smul_apply, smul_eq_mul,
    AlternatingMap.zero_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_assoc] using hz

private theorem pfaffian_uncurry_diagonal {m : ℕ}
    (f : V →ₗ[ℝ] V [⋀^Fin (m+1)]→ₗ[ℝ] ℝ)
    (hf : ∀ x v, f x (Matrix.vecCons x v) = 0) (v : Fin (m+2) → V) :
    ∀ i j : Fin (m+2), v i = v j → i ≠ j → f (v 0) (Fin.tail v) = 0 := by
  have hfirst (j : Fin (m+1)) (h : v 0 = v j.succ) : f (v 0) (Fin.tail v) = 0 := by
    have he := j.insertNth_self_removeNth (Fin.tail v)
    change j.insertNth (v j.succ) (j.removeNth (Fin.tail v)) = Fin.tail v at he
    rw [← he, ← h, AlternatingMap.map_insertNth, hf, smul_zero]
  intro i j hv hne
  revert hv hne
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases (fun _ hne => (hne rfl).elim) (fun j hv _ => hfirst j hv) j
  · refine Fin.cases (fun hv _ => hfirst i hv.symm) (fun j hv hne => ?_) j
    exact (f (v 0)).map_eq_zero_of_eq (Fin.tail v) hv (fun h => hne (congrArg Fin.succ h))

private noncomputable def pfaffianUncurry {m : ℕ}
    (f : V →ₗ[ℝ] V [⋀^Fin (m+1)]→ₗ[ℝ] ℝ)
    (hf : ∀ x v, f x (Matrix.vecCons x v) = 0) : V [⋀^Fin (m+2)]→ₗ[ℝ] ℝ where
  toMultilinearMap := LinearMap.uncurryLeft (M := fun _ : Fin (m+2) => V)
    (AlternatingMap.toMultilinearMapLM ∘ₗ f)
  map_eq_zero_of_eq' v i j h hne := by
    change (LinearMap.uncurryLeft (R := ℝ) (M := fun _ : Fin (m+2) => V)
      (AlternatingMap.toMultilinearMapLM ∘ₗ f)) v = (0 : ℝ)
    rw [LinearMap.uncurryLeft_apply]
    exact pfaffian_uncurry_diagonal f hf v i j h hne

private theorem pfaffianUncurry_curryLeft {m : ℕ}
    (f : V →ₗ[ℝ] V [⋀^Fin (m+1)]→ₗ[ℝ] ℝ) (hf : ∀ x v, f x (Matrix.vecCons x v) = 0) :
    (pfaffianUncurry f hf).curryLeft = f := by
  apply LinearMap.ext
  intro x
  apply AlternatingMap.ext
  intro v
  rfl

private theorem pfaffianForm_step_of_diagonal (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (k : ℕ)
    (hd : ∀ x v, pfaffianContract B (pfaffianForm B k) x (Matrix.vecCons x v) = 0) :
    (pfaffianForm B (k+1)).curryLeft = pfaffianContract B (pfaffianForm B k) := by
  let f := pfaffianContract B (pfaffianForm B k)
  let A := pfaffianUncurry f hd
  have hc : A.curryLeft = f := pfaffianUncurry_curryLeft f hd
  have hp : pfaffianForm B (k+1) =
      ((2*k+2 : ℕ) : ℝ)⁻¹ • AlternatingMap.alternatizeUncurryFin f := rfl
  have hn : ((2*k+2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hp, ← hc, AlternatingMap.alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn, one_smul]
  exact hc

private theorem pfaffianForm_step_contract (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x, B x x = 0) (k : ℕ) :
    (pfaffianForm B (k+1)).curryLeft = pfaffianContract B (pfaffianForm B k) := by
  induction k with
  | zero =>
      have hd (x : V) (v : Fin 0 → V) :
          pfaffianContract B (pfaffianForm B 0) x (Matrix.vecCons x v) = 0 := by
        rw [pfaffianContract_apply, Fin.sum_univ_one]
        simp [hB]
      exact pfaffianForm_step_of_diagonal B 0 hd
  | succ k ih =>
      have hd (x : V) (v : Fin (2*(k+1)) → V) :
          pfaffianContract B (pfaffianForm B (k+1)) x (Matrix.vecCons x v) = 0 := by
        rw [pfaffianContract_vecCons, hB, zero_mul, zero_sub, neg_eq_zero]
        have h (i : Fin (2*k+2)) :
            pfaffianForm B (k+1) (Matrix.vecCons x (i.removeNth v)) =
              pfaffianContract B (pfaffianForm B k) x (i.removeNth v) :=
          congrArg (fun f : V →ₗ[ℝ] V [⋀^Fin (2*k+1)]→ₗ[ℝ] ℝ => f x (i.removeNth v)) ih
        simp_rw [h]
        exact pfaffianContract_repeated_sum B (pfaffianForm B k) x v
      exact pfaffianForm_step_of_diagonal B (k+1) hd

theorem pfaffianForm_vecCons (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x, B x x = 0)
    (k : ℕ) (x : V) (v : Fin (2*k+1) → V) :
    pfaffianForm B (k+1) (Matrix.vecCons x v) =
      ∑ i : Fin (2*k+1), (-1 : ℝ)^i.val * B x (v i) *
        pfaffianForm B k (i.removeNth v) := by
  change (pfaffianForm B (k+1)).curryLeft x v = _
  rw [pfaffianForm_step_contract B hB k, pfaffianContract_apply]

end KacLimitSet2611
