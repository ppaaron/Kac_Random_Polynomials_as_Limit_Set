import KacLimitSet2611.DoubleSignSumsFourier
import Mathlib.Data.ZMod.Basic

/-! Over an odd cyclic group, the second coordinate of the derivative
sum runs through a full period, giving exponential contraction. -/
open Finset

namespace KacLimitSet2611

theorem norm_linearSignCharacter_prod_le
    {q N : ℕ} [NeZero q] (hqN : q≤N) (hq : Odd q)
    (ψ χ : AddChar (ZMod q) ℂ) (hχ : χ≠0) :
    ‖∏ i : Fin N, signCharacterAverage (signAddCharPair ψ χ) ((1:ZMod q),(i.val:ZMod q))‖≤
      Real.exp (-(q:ℝ)/4) := by
  classical
  let φ := signAddCharPair ψ χ
  let v (i : Fin N) : ZMod q × ZMod q := (1,(i.val:ZMod q))
  let z (a : ZMod q) := ψ 2*χ (2*a)
  let e (i : Fin q) := Fin.castLE hqN i
  have hu : IsUnit (2 : ZMod q) := by
    change IsUnit ((2:ℕ):ZMod q)
    rw [ZMod.isUnit_iff_coprime,Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨k,hk⟩ := hq
    omega
  have hne : χ.mulShift 2≠0 := fun h => hχ ((χ.mulShift_unit_eq_one_iff hu).mp h)
  have hz : (∑ a : ZMod q,z a)=0 := by
    unfold z
    rw [←mul_sum]
    change ψ 2*(∑ a : ZMod q,(χ.mulShift 2) a)=0
    rw [AddChar.sum_eq_ite,if_neg hne,mul_zero]
  have hn (a : ZMod q) : ‖1-z a‖^2=2-2*(z a).re := by
    have h₀ : ‖z a‖=1 := by simp [z,AddChar.norm_apply]
    rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm (z a),h₀]
    simp [one_add_one_eq_two]
  have hF (i : Fin q) : φ (v (e i)+v (e i))=z (ZMod.finEquiv q i) := by
    have hi : (ZMod.finEquiv q i : ZMod q)=(i.val:ZMod q) := by
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q =>
        apply ZMod.val_injective (q+1)
        rw [ZMod.val_natCast_of_lt i.isLt]
        rfl
    change ψ ((1:ZMod q)+1)*χ ((i.val:ZMod q)+(i.val:ZMod q))=_
    rw [hi,one_add_one_eq_two,←two_mul]
  have hE : (∑ i : Fin q, ‖1-φ (v (e i)+v (e i))‖^2)=2*(q:ℝ) := by
    simp only [hF]
    calc
      _ = ∑ a : ZMod q, ‖1-z a‖^2 :=
        Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ (fun _ => rfl)
      _ = _ := by
        simp only [hn,sum_sub_distrib,←mul_sum,←Complex.re_sum,hz,Complex.zero_re,mul_zero,
          sub_zero,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
        ring
  let B := univ.image e
  have he : Function.Injective e := Fin.castLE_injective _
  calc
    _ = ∏ i : Fin N, ‖signCharacterAverage φ (v i)‖ := norm_prod _ _
    _ ≤ ∏ i ∈ B, ‖signCharacterAverage φ (v i)‖ :=
      prod_le_prod_of_subset_of_le_one (subset_univ _) (fun _ _ => norm_nonneg _)
        (fun i _ _ => norm_signCharacterAverage_le_one φ (v i))
    _ = ∏ i : Fin q, ‖signCharacterAverage φ (v (e i))‖ := prod_image (fun _ _ _ _ h => he h)
    _ ≤ ∏ i : Fin q, Real.exp (-(‖1-φ (v (e i)+v (e i))‖^2)/8) :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_signCharacterAverage_le_exp _ _)
    _ = _ := by
      rw [←Real.exp_sum,←sum_div,sum_neg_distrib,hE]
      congr 1
      ring

end KacLimitSet2611
