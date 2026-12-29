import KacLimitSet2611.FiniteSignCharacterContraction

/-! Fourier inversion for a sum of independent uniform signs in a
finite abelian group. -/
open Finset

namespace KacLimitSet2611

def signedCombination {A : Type*} [AddCommGroup A] {N : ℕ}
    (v : Fin N → A) (u : Fin N → Bool) : A :=
  ∑ i : Fin N, if u i then v i else -v i

private theorem addChar_signedCombination_eq_prod {A : Type*} [AddCommGroup A]
    (χ : AddChar A ℂ) {N : ℕ} (v : Fin N → A) (u : Fin N → Bool) :
    χ (signedCombination v u)=∏ i : Fin N, χ (if u i then v i else -v i) := by
  unfold signedCombination
  classical
  generalize (univ : Finset (Fin N)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,AddChar.map_add_eq_mul,ih]

theorem sum_addChar_signedCombination_eq {A : Type*} [AddCommGroup A]
    (χ : AddChar A ℂ) {N : ℕ} (v : Fin N → A) :
    (∑ u : Fin N → Bool, χ (signedCombination v u)) =
      (∏ i : Fin N, signCharacterAverage χ (v i))*(2:ℂ)^N := by
  classical
  simp only [addChar_signedCombination_eq_prod]
  rw [←Fintype.prod_sum (fun (i : Fin N) (b : Bool) => χ (if b then v i else -v i))]
  have h (i : Fin N) :
      (∑ b : Bool, χ (if b then v i else -v i)) = signCharacterAverage χ (v i)*2 := by
    rw [Fintype.sum_bool,signCharacterAverage]
    simp only [Bool.false_eq_true,if_true,if_false]
    ring
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

noncomputable def signedCombinationZeroCount {A : Type*} [AddCommGroup A]
    {N : ℕ} (v : Fin N → A) : ℕ := by
  classical
  exact (univ.filter (fun u : Fin N → Bool => signedCombination v u=0)).card

theorem signedCombinationZeroCount_eq_character_sum
    {A : Type*} [AddCommGroup A] [Fintype A] {N : ℕ} (v : Fin N → A) :
    (signedCombinationZeroCount v:ℂ)/(2:ℂ)^N =
      (∑ χ : AddChar A ℂ, ∏ i : Fin N, signCharacterAverage χ (v i))/(Fintype.card A:ℂ) := by
  classical
  have h : (signedCombinationZeroCount v:ℂ)*(Fintype.card A:ℂ) =
      (∑ χ : AddChar A ℂ, ∏ i : Fin N, signCharacterAverage χ (v i))*(2:ℂ)^N := by
    calc
      _ = ∑ u : Fin N → Bool, ∑ χ : AddChar A ℂ, χ (signedCombination v u) := by
        simp only [AddChar.sum_apply_eq_ite,signedCombinationZeroCount]
        rw [←Finset.sum_filter]
        simp
      _ = _ := by
        rw [Finset.sum_comm,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun χ _ => sum_addChar_signedCombination_eq χ v)
  have hc : (Fintype.card A:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hc]
  simpa only [mul_comm (2^N : ℂ)] using h

theorem signedCombinationZeroCount_div_pow_le_of_character_bound
    {A : Type*} [AddCommGroup A] [Fintype A] {N : ℕ} (v : Fin N → A)
    {η : ℝ} (hη : 0≤η)
    (h : ∀ χ : AddChar A ℂ, χ≠0 → ‖∏ i : Fin N, signCharacterAverage χ (v i)‖≤η) :
    (signedCombinationZeroCount v:ℝ)/(2:ℝ)^N ≤ (Fintype.card A:ℝ)⁻¹+η := by
  classical
  let F (χ : AddChar A ℂ) := ∏ i : Fin N, signCharacterAverage χ (v i)
  have h0 : F 0=1 := by simp [F,signCharacterAverage,show (1:ℂ)+1=2 by norm_num]
  have hA : (0:ℝ)<Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ = ‖(signedCombinationZeroCount v:ℂ)/(2:ℂ)^N‖ := by
      rw [norm_div,norm_pow,Complex.norm_ofNat,norm_natCast]
    _ = ‖∑ χ : AddChar A ℂ,F χ‖/(Fintype.card A:ℝ) := by
      rw [signedCombinationZeroCount_eq_character_sum,norm_div,norm_natCast]
    _ ≤ (1+(Fintype.card A:ℝ)*η)/(Fintype.card A:ℝ) := by
      apply div_le_div_of_nonneg_right _ hA.le
      refine (norm_sum_le _ _).trans ?_
      rw [←add_sum_erase _ _ (mem_univ (0 : AddChar A ℂ)),h0,norm_one]
      apply add_le_add_right
      calc
        _ ≤ ∑ _χ ∈ (univ.erase (0 : AddChar A ℂ)), η :=
          sum_le_sum (fun χ hχ => h χ (ne_of_mem_erase hχ))
        _ ≤ (Fintype.card A:ℝ)*η := by
          simp only [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hη
          exact_mod_cast (card_erase_le.trans_eq (by simp))
    _ = _ := by field_simp [hA.ne']

end KacLimitSet2611
