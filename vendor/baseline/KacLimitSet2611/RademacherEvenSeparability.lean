import KacLimitSet2611.RootCounts
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

/-! For even degree, reducing a sign polynomial times X-1 modulo two
gives X^(n+1)-1, which has no repeated roots. The resultant lifts the
nonvanishing to characteristic zero. -/
open Polynomial Finset

namespace KacLimitSet2611

private theorem separable_real_map_of_separable_zmod_map {p : ℤ[X]} {m k : ℕ}
    (hp : p.natDegree = m) (hd : p.derivative.natDegree = k)
    (hpm : (p.map (Int.castRingHom (ZMod 2))).natDegree = m)
    (hdm : (p.derivative.map (Int.castRingHom (ZMod 2))).natDegree = k)
    (hs : (p.map (Int.castRingHom (ZMod 2))).Separable) :
    (p.map (Int.castRingHom ℝ)).Separable := by
  let f := Int.castRingHom (ZMod 2)
  let g := Int.castRingHom ℝ
  have hfdeg : (p.map f).natDegree = m := hpm
  have hfder : (p.derivative.map f).natDegree = k := hdm
  have hZ : (p.map f).resultant (p.derivative.map f) m k ≠ 0 := by
    rw [←hfdeg,←hfder,←derivative_map]
    exact Polynomial.resultant_ne_zero _ _ hs
  have hI : p.resultant p.derivative m k ≠ 0 := fun hz => hZ (by
    rw [resultant_map_map,hz,map_zero])
  have hg : Function.Injective g := Int.cast_injective
  have hR : (p.map g).resultant (p.derivative.map g) m k ≠ 0 := by
    rw [resultant_map_map]
    exact fun hz => hI (hg (hz.trans (map_zero g).symm))
  have hpR : (p.map g).natDegree=m := (natDegree_map_eq_of_injective hg p).trans hp
  have hdR : (p.derivative.map g).natDegree=k := (natDegree_map_eq_of_injective hg p.derivative).trans hd
  rw [separable_def,derivative_map]
  by_contra hn
  have hpne : p ≠ 0 := by
    intro h
    exact hs.ne_zero (by simp [h])
  have hpRne : p.map g ≠ 0 := by
    intro h
    apply hpne
    exact (Polynomial.map_injective _ hg) (h.trans (Polynomial.map_zero g).symm)
  apply hR
  rw [←hpR,←hdR]
  exact resultant_eq_zero_iff.mpr ⟨Or.inl hpRne,hn⟩

theorem kacPolynomial_separable_of_signs_of_even (ξ : ℕ → ℝ) (n : ℕ) (hEven : Even n)
    (hξ : ∀ i, ξ i = 1 ∨ ξ i = -1) : (kacPolynomial ξ n).Separable := by
  let u (j : ℕ) : ℤ := if ξ j=1 then 1 else -1
  have hu (j : ℕ) : (u j:ℝ)=ξ j := by rcases hξ j with h | h <;> norm_num [u,h]
  let P : ℤ[X] := ∑ j ∈ range (n+1), C (u j)*X^j
  let Q : ℤ[X] := (X-1)*P
  let f := Int.castRingHom (ZMod 2)
  let g := Int.castRingHom ℝ
  have hP : P.map f=∑ j ∈ range (n+1), (X: (ZMod 2)[X])^j := by
    simp only [P,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_X]
    apply Finset.sum_congr rfl
    intro j hj
    have hneg : (-1:ZMod 2)=1 := by decide
    have hval : f (u j)=1 := by
      by_cases h : ξ j=1
      · simp [u,h]
      · simp only [u,if_neg h,map_neg,map_one,hneg]
    simp [hval]
  have hQ : Q.map f=(X:(ZMod 2)[X])^(n+1)-C 1 := by
    simp only [Q,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one,hP,C_1]
    exact mul_geom_sum X (n+1)
  have hn₂ : ((n+1:ℕ):ZMod 2) ≠ 0 := by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff (ZMod 2) 2 (n+1)).mp h
    obtain ⟨j,hj⟩ := hEven
    omega
  have hsep : (Q.map f).Separable := by
    rw [hQ]
    exact separable_X_pow_sub_C _ hn₂ one_ne_zero
  have hQd : (Q.map f).natDegree=n+1 := by rw [hQ,natDegree_X_pow_sub_C]
  have hQ'd : (Q.derivative.map f).natDegree=n := by
    rw [←derivative_map,hQ,derivative_sub,derivative_C,sub_zero,derivative_X_pow,
      natDegree_C_mul_X_pow _ _ hn₂]
    omega
  have hPn : P.natDegree ≤ n := by
    unfold P
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  have hQn : Q.natDegree=n+1 := by
    apply le_antisymm _ (hQd ▸ natDegree_map_le (p:=Q) (f:=f))
    refine natDegree_mul_le.trans ?_
    rw [←C_1,natDegree_X_sub_C]
    omega
  have hQ'n : Q.derivative.natDegree=n := by
    apply le_antisymm _ (hQ'd ▸ natDegree_map_le (p:=Q.derivative) (f:=f))
    have h := natDegree_derivative_le Q
    omega
  have hS := separable_real_map_of_separable_zmod_map hQn hQ'n hQd hQ'd hsep
  have hMap : P.map g=kacPolynomial ξ n := by
    simp only [P,kacPolynomial,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,map_X]
    exact Finset.sum_congr rfl (fun j _ => by rw [show g (u j)=ξ j from hu j])
  rw [show Q.map g=(X-1)*kacPolynomial ξ n by
    simp only [Q,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one,hMap]] at hS
  exact hS.of_mul_right

end KacLimitSet2611
