import Mathlib

/-! A prescribed monic square over ZMod 3 fixes the low coefficient
block once the higher coefficients have been specified. -/
open Polynomial Finset

namespace KacLimitSet2611

def signModThree (b : Bool) : ZMod 3 :=
  if b then 1 else -1

theorem signModThree_injective : Function.Injective signModThree := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : signModThree _ ≠ signModThree _) h)

noncomputable def signPolynomialModThree {m : ℕ} (u : Fin m → Bool) : (ZMod 3)[X] :=
  ∑ j : Fin m, C (signModThree (u j))*X^j.val

theorem signPolynomialModThree_coeff {m : ℕ} (u : Fin m → Bool) (j : Fin m) :
    (signPolynomialModThree u).coeff j.val=signModThree (u j) := by
  classical
  rw [signPolynomialModThree,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have hi' : i.val≠j.val := fun he => hi (Fin.ext he)
    simp [Ne.symm hi']
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem signPolynomialModThree_injective (m : ℕ) :
    Function.Injective (signPolynomialModThree (m:=m)) := by
  intro u v h
  funext j
  apply signModThree_injective
  rw [←signPolynomialModThree_coeff u j,←signPolynomialModThree_coeff v j,h]

private theorem natDegree_signPolynomialModThree_le {m : ℕ} (u : Fin m → Bool) :
    (signPolynomialModThree u).natDegree ≤ m-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have h := j.isLt; omega)

theorem signPolynomialModThree_low_block_unique {d : ℕ} (hd : 0<d)
    {F : (ZMod 3)[X]} (hDegree : F.natDegree=d) (P : (ZMod 3)[X])
    {u v : Fin (2*d) → Bool}
    (hu : F^2 ∣ signPolynomialModThree u+P)
    (hv : F^2 ∣ signPolynomialModThree v+P) :
    u=v := by
  have hsub := dvd_sub hu hv
  rw [add_sub_add_right_eq_sub] at hsub
  by_contra h
  have hn : signPolynomialModThree u-signPolynomialModThree v≠0 :=
    sub_ne_zero.mpr (fun hh => h (signPolynomialModThree_injective (2*d) hh))
  have h₁ := natDegree_le_of_dvd hsub hn
  rw [natDegree_pow,hDegree] at h₁
  have h₂ := (natDegree_sub_le _ _).trans
    (max_le (natDegree_signPolynomialModThree_le u) (natDegree_signPolynomialModThree_le v))
  omega

theorem card_signPolynomialModThree_square_divisibility_fibers
    {d : ℕ} (hd : 0<d) {F : (ZMod 3)[X]} (hDegree : F.natDegree=d)
    {T : Type*} [Finite T] (tail : T → (ZMod 3)[X]) :
    Nat.card {u : (Fin (2*d) → Bool) × T | F^2 ∣ signPolynomialModThree u.1+tail u.2}
      ≤ Nat.card T := by
  apply Nat.card_le_card_of_injective (fun u => u.1.2)
  intro u v h
  change u.1.2 = v.1.2 at h
  apply Subtype.ext
  apply Prod.ext
  · apply signPolynomialModThree_low_block_unique hd hDegree (tail u.1.2) u.2
    rw [h]
    exact v.2
  · exact h

theorem card_monic_polynomials_modThree_of_natDegree (d : ℕ) :
    Nat.card {p : (ZMod 3)[X] | p.Monic ∧ p.natDegree=d} ≤ 3^d := by
  calc
    _ ≤ Nat.card (Fin d → ZMod 3) := by
      apply Nat.card_le_card_of_injective (fun p i => p.1.coeff i.val)
      intro p q h
      apply Subtype.ext
      ext j
      rcases lt_trichotomy j d with hj | rfl | hj
      · exact congrFun h ⟨j,hj⟩
      · have hp : p.1.coeff j = p.1.leadingCoeff := by simpa only [p.2.2] using coeff_natDegree (p:=p.1)
        have hq : q.1.coeff j = q.1.leadingCoeff := by simpa only [q.2.2] using coeff_natDegree (p:=q.1)
        rw [hp,hq,p.2.1,q.2.1]
      · have hp : p.1.natDegree < j := p.2.2.trans_lt hj
        have hq : q.1.natDegree < j := q.2.2.trans_lt hj
        rw [coeff_eq_zero_of_natDegree_lt hp,coeff_eq_zero_of_natDegree_lt hq]
    _ = _ := by rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; simp

end KacLimitSet2611
