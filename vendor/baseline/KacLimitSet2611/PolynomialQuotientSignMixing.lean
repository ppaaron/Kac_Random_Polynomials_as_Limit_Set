import KacLimitSet2611.IndependentSignFourier
import KacLimitSet2611.PolynomialQuotientPowerBlocks
import KacLimitSet2611.ModularSquareFactorCardinals

/-! A modular square-divisibility bound with an odd, potentially growing
modulus. Complete blocks of quotient powers contract every nontrivial
Fourier component. -/
open Polynomial Finset

namespace KacLimitSet2611

theorem adjoinRoot_mk_signPolynomialOfBool_eq_signedCombination
    {R : Type*} [CommRing R] {P : R[X]} {N : ℕ} (u : Fin N → Bool) :
    AdjoinRoot.mk P (signPolynomialOfBool R u)=
      signedCombination (fun i : Fin N => (AdjoinRoot.root P)^i.val) u := by
  simp only [signPolynomialOfBool,signedCombination,map_sum,map_mul,map_pow,AdjoinRoot.mk_X]
  apply sum_congr rfl
  intro j _
  cases u j <;> simp [signCoefficient]

theorem norm_signCharacterAverage_prod_adjoinRoot_pow_le
    {q N : ℕ} [NeZero q] (hq : Odd q) {P : (ZMod q)[X]} (hP : P.Monic)
    (hC : IsUnit (P.coeff 0)) [Finite (AdjoinRoot P)]
    (χ : AddChar (AdjoinRoot P) ℂ) (hχ : χ≠0) :
    ‖∏ i : Fin N, signCharacterAverage χ ((AdjoinRoot.root P)^i.val)‖ ≤
      Real.exp (-((N/P.natDegree:ℕ):ℝ)/(8*(q:ℝ)^2)) := by
  classical
  let m := P.natDegree
  let B := N/m
  let r := AdjoinRoot.root P
  have hb := Nat.div_mul_le_self N m
  choose i hi using fun b : Fin B =>
    exists_addChar_ne_one_on_consecutive_adjoinRoot_powers hP hC χ hχ (b.val*m)
  have hu (b : Fin B) : b.val*m+(i b).val < (b.val+1)*m := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_lt_add_left (i b).isLt _
  let j (b : Fin B) : Fin N :=
    ⟨b.val*m+(i b).val,(hu b).trans_le
      ((Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.isLt)).trans hb)⟩
  have hj : StrictMono j := by
    intro a b hab
    change a.val*m+(i a).val < b.val*m+(i b).val
    exact (hu a).trans_le ((Nat.mul_le_mul_right m (Nat.succ_le_of_lt hab)).trans
      (Nat.le_add_right _ _))
  let S := (univ : Finset (Fin B)).image j
  have hS : S.card=B := by rw [card_image_of_injective _ hj.injective,card_univ,Fintype.card_fin]
  let f (l : Fin N) := ‖signCharacterAverage χ (r^l.val)‖
  let c := Real.exp (-1/(8*(q:ℝ)^2))
  have hqR : (q:AdjoinRoot P)=0 := by
    rw [←map_natCast (algebraMap (ZMod q) (AdjoinRoot P)),ZMod.natCast_self,map_zero]
  have hsmall (l : Fin N) (hl : l∈S) : f l≤c := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hl
    apply norm_signCharacterAverage_le_exp_of_odd_exponent hq χ _ _ (hi b)
    rw [nsmul_eq_mul,hqR,zero_mul]
  rw [norm_prod]
  change (∏ l : Fin N, f l) ≤ _
  calc
    _ ≤ ∏ l ∈ S, f l := prod_le_prod_of_subset_of_le_one (subset_univ _)
      (fun _ _ => norm_nonneg _) (fun _ _ _ => norm_signCharacterAverage_le_one _ _)
    _ ≤ ∏ l ∈ S, c := Finset.prod_le_prod (fun _ _ => norm_nonneg _) hsmall
    _ = c^S.card := Finset.prod_const _
    _ = _ := by rw [hS,←Real.exp_nat_mul]; congr 1; ring

theorem signPolynomialOfBool_modulus_divisibility_fraction_le
    {q N : ℕ} [NeZero q] (hq : Odd q) {P : (ZMod q)[X]} (hP : P.Monic)
    (hC : IsUnit (P.coeff 0)) :
    ((modularDivisibilitySignPatterns N P).card:ℝ) /
        (2:ℝ)^N ≤ (q:ℝ)^(- (P.natDegree:ℤ)) +
          Real.exp (-((N/P.natDegree:ℕ):ℝ)/(8*(q:ℝ)^2)) := by
  classical
  let A := AdjoinRoot P
  let e : A ≃ (Fin P.natDegree → ZMod q) :=
    (AdjoinRoot.powerBasis' hP).basis.equivFun.toEquiv
  letI : Fintype A := Fintype.ofEquiv _ e.symm
  have hCard : Fintype.card A=q^P.natDegree := by
    rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have he : (modularDivisibilitySignPatterns N P).card =
      signedCombinationZeroCount (fun i : Fin N => (AdjoinRoot.root P)^i.val) := by
    unfold signedCombinationZeroCount modularDivisibilitySignPatterns
    congr 1
    ext u
    simp only [mem_filter,mem_univ,true_and,←AdjoinRoot.mk_eq_zero (f:=P),
      adjoinRoot_mk_signPolynomialOfBool_eq_signedCombination]
  rw [he,zpow_neg,zpow_natCast]
  have h := signedCombinationZeroCount_div_pow_le_of_character_bound (A:=A)
    (fun i : Fin N => (AdjoinRoot.root P)^i.val)
    (Real.exp_pos (-((N/P.natDegree:ℕ):ℝ)/(8*(q:ℝ)^2))).le
    (fun χ hc => norm_signCharacterAverage_prod_adjoinRoot_pow_le hq hP hC χ hc)
  rw [hCard,Nat.cast_pow] at h
  exact h

end KacLimitSet2611
