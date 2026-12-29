import KacLimitSet2611.LittlewoodPolynomial
import KacLimitSet2611.RademacherModThreeSquareFibers

/-! Counting possible modular factors and the sign patterns satisfying a
prescribed square divisibility condition. -/
open Finset Polynomial

namespace KacLimitSet2611

def MonicSignConstantFactor (q d : ℕ) :=
  {p : (ZMod q)[X] | p.Monic ∧ p.natDegree=d ∧ (p.coeff 0=1 ∨ p.coeff 0=-1)}

private noncomputable def monicSignConstantFactorEncoding {q d : ℕ}
    (p : MonicSignConstantFactor q d) : Bool × (Fin (d-1) → ZMod q) :=
  (decide (p.1.coeff 0=1),fun j => p.1.coeff (j.val+1))

private theorem monicSignConstantFactorEncoding_injective {q d : ℕ} (hd : 0<d) :
    Function.Injective (monicSignConstantFactorEncoding (q:=q) (d:=d)) := by
  intro p r he
  have hraw (s : MonicSignConstantFactor q d) :
      signCoefficient (ZMod q) (monicSignConstantFactorEncoding s).1=s.1.coeff 0 := by
    by_cases h : s.1.coeff 0=1
    · simp [monicSignConstantFactorEncoding,signCoefficient,h]
    · have hm := s.2.2.2.resolve_left h
      simpa only [monicSignConstantFactorEncoding,signCoefficient,decide_eq_false_iff_not.mpr h,
        Bool.false_eq_true,if_false] using hm.symm
  apply Subtype.ext
  ext j
  by_cases hj₀ : j=0
  · subst j
    rw [←hraw p,←hraw r,he]
  rcases lt_trichotomy j d with hj | rfl | hj
  · let i : Fin (d-1) := ⟨j-1,by omega⟩
    have h := congrFun (congrArg Prod.snd he) i
    have hi : i.val+1=j := by dsimp [i]; omega
    change p.1.coeff (i.val+1)=r.1.coeff (i.val+1) at h
    rwa [hi] at h
  · have hp : p.1.coeff j=1 := by simpa only [p.2.2.1] using p.2.1.coeff_natDegree
    have hr : r.1.coeff j=1 := by simpa only [r.2.2.1] using r.2.1.coeff_natDegree
    exact hp.trans hr.symm
  · rw [coeff_eq_zero_of_natDegree_lt (p.2.2.1.trans_lt hj),
      coeff_eq_zero_of_natDegree_lt (r.2.2.1.trans_lt hj)]

@[reducible]
noncomputable def fintypeMonicSignConstantFactor {q d : ℕ} [NeZero q] (hd : 0<d) :
    Fintype (MonicSignConstantFactor q d) :=
  Fintype.ofInjective _ (monicSignConstantFactorEncoding_injective hd)

theorem card_monicSignConstantFactor_le {q d : ℕ} [NeZero q] (hd : 0<d) :
    Nat.card (MonicSignConstantFactor q d) ≤ 2*q^(d-1) := by
  calc
    _ ≤ Nat.card (Bool × (Fin (d-1) → ZMod q)) :=
      Nat.card_le_card_of_injective _ (monicSignConstantFactorEncoding_injective hd)
    _ = _ := by
      rw [Nat.card_prod,Nat.card_fun]
      simp [Nat.card_eq_fintype_card,ZMod.card]

noncomputable def modularDivisibilitySignPatterns {q : ℕ} (N : ℕ) (p : (ZMod q)[X]) :
    Finset (Fin N → Bool) := by
  classical
  exact univ.filter (fun u => p ∣ signPolynomialOfBool (ZMod q) u)

noncomputable def modularSquareFactorSignPatterns (q d N : ℕ) :
    Finset (Fin N → Bool) := by
  classical
  exact univ.filter (fun u => ∃ p : MonicSignConstantFactor q d,
    p.1^2 ∣ signPolynomialOfBool (ZMod q) u)

theorem card_modularSquareFactorSignPatterns_le_of_fixed_factor
    {q d N : ℕ} [NeZero q] (hd : 0<d) {B : ℝ} (hB : 0≤B)
    (h : ∀ p : MonicSignConstantFactor q d,
      ((modularDivisibilitySignPatterns N (p.1^2)).card:ℝ)/(2:ℝ)^N ≤ B) :
    ((modularSquareFactorSignPatterns q d N).card:ℝ)/(2:ℝ)^N ≤
      (2:ℝ)*(q:ℝ)^(d-1)*B := by
  classical
  letI := fintypeMonicSignConstantFactor (q:=q) hd
  have he : modularSquareFactorSignPatterns q d N =
      (univ : Finset (MonicSignConstantFactor q d)).biUnion
        (fun p => modularDivisibilitySignPatterns N (p.1^2)) := by
    ext u
    simp [modularSquareFactorSignPatterns,modularDivisibilitySignPatterns]
  rw [he]
  have hc : (Fintype.card (MonicSignConstantFactor q d):ℝ)≤2*(q:ℝ)^(d-1) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α:=MonicSignConstantFactor q d) ▸
      card_monicSignConstantFactor_le (q:=q) hd)
  calc
    _ ≤ (∑ p : MonicSignConstantFactor q d, (modularDivisibilitySignPatterns N (p.1^2)).card:ℕ) /
        (2:ℝ)^N := div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)
    _ = ∑ p : MonicSignConstantFactor q d,
        ((modularDivisibilitySignPatterns N (p.1^2)).card:ℝ)/(2:ℝ)^N := by
      rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _p : MonicSignConstantFactor q d, B := Finset.sum_le_sum (fun p _ => h p)
    _ = (Fintype.card (MonicSignConstantFactor q d):ℝ)*B := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hB

theorem card_modThree_square_divisibility_sign_patterns
    {d N : ℕ} (hd : 0<d) (hN : 2*d≤N)
    (p : MonicSignConstantFactor 3 d) :
    (modularDivisibilitySignPatterns N (p.1^2)).card≤2^(N-2*d) := by
  classical
  let S := modularDivisibilitySignPatterns N (p.1^2)
  let T := Fin (N-2*d) → Bool
  let f (a : S) : T := fun j => a.1 ⟨2*d+j.val,by have hj := j.isLt; omega⟩
  have hInj : Function.Injective f := by
    intro a b h
    suffices he : signPolynomialOfBool (ZMod 3) a.1=signPolynomialOfBool (ZMod 3) b.1 by
      apply Subtype.ext
      funext i
      have hb : signCoefficient (ZMod 3) (a.1 i)=signCoefficient (ZMod 3) (b.1 i) := by
        rw [←signPolynomialOfBool_coeff a.1 i,←signPolynomialOfBool_coeff b.1 i,he]
      exact signModThree_injective hb
    have hDegree : (signPolynomialOfBool (ZMod 3) a.1-
        signPolynomialOfBool (ZMod 3) b.1).natDegree≤2*d-1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_sub]
      by_cases htop : j<N
      · let k : Fin (N-2*d) := ⟨j-2*d,by omega⟩
        have hval : 2*d+k.val=j := by dsimp [k]; omega
        let l : Fin N := ⟨2*d+k.val,by omega⟩
        have hl : l.val=j := hval
        rw [←hl,signPolynomialOfBool_coeff a.1 l,signPolynomialOfBool_coeff b.1 l]
        have hp := congrFun h k
        change a.1 l=b.1 l at hp
        rw [hp,sub_self]
      · have nh : 0<N := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by rw [signPolynomialOfBool_natDegree nh]; omega),
            coeff_eq_zero_of_natDegree_lt (by rw [signPolynomialOfBool_natDegree nh]; omega),sub_self]
    by_contra hh
    have ha := (mem_filter.mp a.2).2
    have hb := (mem_filter.mp b.2).2
    have hD := natDegree_le_of_dvd (dvd_sub ha hb) (sub_ne_zero.mpr hh)
    rw [natDegree_pow,p.2.2.1] at hD
    omega
  have h := Nat.card_le_card_of_injective f hInj
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,S,T] using h

end KacLimitSet2611
