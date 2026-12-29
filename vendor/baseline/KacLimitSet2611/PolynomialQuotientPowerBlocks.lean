import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! A monic polynomial with unit constant coefficient has an invertible
root in its polynomial quotient. Each consecutive block of powers of
that root is a basis, so every nontrivial additive character detects
at least one element of each block. -/
open Polynomial Finset

namespace KacLimitSet2611

theorem adjoinRoot_isUnit_root_of_unit_constant {R : Type*} [CommRing R] {P : R[X]}
    (h : IsUnit (P.coeff 0)) : IsUnit (AdjoinRoot.root P) := by
  obtain ⟨Q,hQ⟩ := Polynomial.X_dvd_iff.mpr (show (P-C (P.coeff 0)).coeff 0=0 by simp)
  have he := congrArg (AdjoinRoot.mk P) hQ
  rw [map_sub,AdjoinRoot.mk_self,zero_sub,map_mul,AdjoinRoot.mk_X] at he
  have hU : IsUnit (-(AdjoinRoot.mk P) (C (P.coeff 0))) := (h.map (AdjoinRoot.of P)).neg
  exact isUnit_of_mul_isUnit_left (he ▸ hU)

private theorem addChar_sum_as_prod {A : Type*} [AddCommGroup A]
    (χ : AddChar A ℂ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i)=∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h,χ.map_add_eq_mul,ih]

theorem exists_addChar_ne_one_on_consecutive_adjoinRoot_powers
    {q : ℕ} [NeZero q] {P : (ZMod q)[X]} (hM : P.Monic) (hC : IsUnit (P.coeff 0))
    (χ : AddChar (AdjoinRoot P) ℂ) (hχ : χ≠0) (b : ℕ) :
    ∃ j : Fin P.natDegree, χ ((AdjoinRoot.root P)^(b+j.val))≠1 := by
  classical
  by_contra! h
  apply hχ
  ext x
  change χ x=1
  obtain ⟨u,hu⟩ := (adjoinRoot_isUnit_root_of_unit_constant hC).pow b
  let y : AdjoinRoot P := ↑u⁻¹*x
  have he : (AdjoinRoot.root P)^b*y=x := by
    rw [←hu]
    simp [y,←mul_assoc]
  let B := (AdjoinRoot.powerBasis' hM).basis
  have hB (i : Fin P.natDegree) : B i=(AdjoinRoot.root P)^i.val :=
    (AdjoinRoot.powerBasis' hM).basis_eq_pow i
  rw [←he,←B.sum_repr y,mul_sum,addChar_sum_as_prod χ]
  apply Finset.prod_eq_one
  intro j _
  rw [mul_smul_comm,hB,←pow_add]
  let a := B.repr y j
  let v := (AdjoinRoot.root P)^(b+j.val)
  have hz : (a.val : ZMod q)=a := ZMod.natCast_zmod_val a
  have heq : a • v=a.val • v := calc
    _ = (a.val : ZMod q) • v := by rw [hz]
    _ = _ := by rw [Algebra.smul_def,map_natCast,nsmul_eq_mul]
  change χ (a • v)=1
  rw [heq,χ.map_nsmul_eq_pow]
  exact (congrArg (fun z : ℂ => z^a.val) (h j)).trans (one_pow _)


end KacLimitSet2611
