import KacLimitSet2611.IndependentSignFourier

/-! Fourier inversion with two additive coordinates. The characters
trivial on the second coordinate give the exact first-coordinate
probability divided by the size of the second group. -/
open Finset

namespace KacLimitSet2611

def signAddCharPair {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ψ : AddChar A ℂ) (χ : AddChar B ℂ) : AddChar (A×B) ℂ :=
  ψ.compAddMonoidHom (AddMonoidHom.fst A B) *
    χ.compAddMonoidHom (AddMonoidHom.snd A B)

@[simp]
theorem signAddCharPair_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ψ : AddChar A ℂ) (χ : AddChar B ℂ) (x : A×B) :
    signAddCharPair ψ χ x=ψ x.1*χ x.2 := rfl

private def addCharPairEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    (AddChar B ℂ × AddChar A ℂ) ≃ AddChar (A×B) ℂ where
  toFun p := signAddCharPair p.2 p.1
  invFun χ := (χ.compAddMonoidHom (AddMonoidHom.inr A B),
    χ.compAddMonoidHom (AddMonoidHom.inl A B))
  left_inv p := by
    apply Prod.ext
    · ext b
      simp
    · ext a
      simp
  right_inv χ := by
    ext x
    rcases x with ⟨a,b⟩
    change χ (a,0)*χ (0,b)=χ (a,b)
    rw [←χ.map_add_eq_mul]
    simp

theorem signedCombinationPairZeroCount_fraction_le
    {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    {N : ℕ} (u : Fin N → A) (v : Fin N → B) {η : ℝ} (hη : 0≤η)
    (h : ∀ (ψ : AddChar A ℂ) (χ : AddChar B ℂ), χ≠0 →
      ‖∏ i : Fin N, signCharacterAverage (signAddCharPair ψ χ) (u i,v i)‖≤η) :
    (signedCombinationZeroCount (fun i => (u i,v i)):ℝ)/(2:ℝ)^N ≤
      ((signedCombinationZeroCount u:ℝ)/(2:ℝ)^N)/(Fintype.card B:ℝ)+η := by
  classical
  let P (χ : AddChar B ℂ) (ψ : AddChar A ℂ) :=
    ∏ i : Fin N, signCharacterAverage (signAddCharPair ψ χ) (u i,v i)
  let S := ∑ ψ : AddChar A ℂ, ∏ i : Fin N, signCharacterAverage ψ (u i)
  let T := ∑ χ ∈ (univ.erase (0 : AddChar B ℂ)), ∑ ψ : AddChar A ℂ, P χ ψ
  let e := addCharPairEquiv A B
  have hzero : (∑ ψ : AddChar A ℂ, P 0 ψ)=S := by
    simp [P,S,signCharacterAverage]
  have hsum : (∑ χ : AddChar (A×B) ℂ,
      ∏ i : Fin N, signCharacterAverage χ (u i,v i))=S+T := by
    calc
      _ = ∑ p : AddChar B ℂ × AddChar A ℂ, P p.1 p.2 := by
        symm
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_prod_type,←add_sum_erase _ _ (mem_univ (0 : AddChar B ℂ)),hzero]
  have h₀ := signedCombinationZeroCount_eq_character_sum u
  have hS : ‖S‖/(Fintype.card A:ℝ)=(signedCombinationZeroCount u:ℝ)/(2:ℝ)^N := by
    have hh := congrArg norm h₀
    simpa only [S,norm_div,norm_pow,norm_natCast,Complex.norm_ofNat] using hh.symm
  have hT : ‖T‖≤(Fintype.card A:ℝ)*(Fintype.card B:ℝ)*η := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _χ ∈ (univ.erase (0 : AddChar B ℂ)), (Fintype.card A:ℝ)*η :=
        sum_le_sum (fun χ hχ => (norm_sum_le _ _).trans (by
          have he := sum_le_sum (fun ψ (_ : ψ∈(univ : Finset (AddChar A ℂ))) =>
            h ψ χ (ne_of_mem_erase hχ))
          simpa only [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq] using he))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hcard : ((univ.erase (0 : AddChar B ℂ)).card:ℝ)≤Fintype.card B := by
          have hh := card_erase_le (s:=(univ : Finset (AddChar B ℂ))) (a:=0)
          rw [card_univ,AddChar.card_eq] at hh
          exact_mod_cast hh
        have hb := mul_le_mul_of_nonneg_right hcard (show 0≤(Fintype.card A:ℝ)*η by positivity)
        nlinarith only [hb]
  have hA : (0:ℝ)<Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0:ℝ)<Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hC := signedCombinationZeroCount_eq_character_sum (fun i => (u i,v i))
  rw [hsum,Fintype.card_prod,Nat.cast_mul] at hC
  calc
    _ = ‖(signedCombinationZeroCount (fun i => (u i,v i)):ℂ)/(2:ℂ)^N‖ := by
      rw [norm_div,norm_natCast,norm_pow,Complex.norm_ofNat]
    _ = ‖S+T‖/((Fintype.card A:ℝ)*(Fintype.card B:ℝ)) := by
      rw [hC,norm_div,norm_mul,norm_natCast,norm_natCast]
    _ ≤ (‖S‖+(Fintype.card A:ℝ)*(Fintype.card B:ℝ)*η)/
        ((Fintype.card A:ℝ)*(Fintype.card B:ℝ)) :=
      div_le_div_of_nonneg_right ((norm_add_le _ _).trans (by linarith only [hT])) (by positivity)
    _ = _ := by
      rw [←hS]
      field_simp [hA.ne',hB.ne']

end KacLimitSet2611
