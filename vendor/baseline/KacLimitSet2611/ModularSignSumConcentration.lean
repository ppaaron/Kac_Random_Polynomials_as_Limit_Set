import KacLimitSet2611.IndependentSignFourier
import KacLimitSet2611.UniformSignedSubsetConcentration
import Mathlib.Data.ZMod.Basic

/-! A first-coordinate atom modulo a modulus comparable to the number
of signs is the union of a bounded number of integer atoms. -/
open Finset

namespace KacLimitSet2611

private def signSetEquiv (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun u := univ.filter (fun i => u i=true)
  invFun U i := decide (i∈U)
  left_inv u := by
    funext i
    cases h : u i <;> simp [h]
  right_inv U := by
    ext i
    simp

theorem signIntegerAtom_fraction_le {N : ℕ} (hN : 0<N) (a : ℤ) :
    (((univ.filter (fun u : Fin N → Bool =>
      signedCombination (fun _ : Fin N => (1:ℤ)) u=a)).card:ℝ)/(2:ℝ)^N)≤
      2/Real.sqrt (N:ℝ) := by
  classical
  let C := univ.filter (fun u : Fin N → Bool => signedCombination (fun _ : Fin N => (1:ℤ)) u=a)
  let D := (univ : Finset (Finset (Fin N))).filter (fun U => signedSubsetSum (fun _ => (1:ℝ)) U=(a:ℝ))
  have hcard : C.card=D.card := by
    apply Finset.card_bijective (signSetEquiv N) (signSetEquiv N).bijective
    intro u
    have he : ((signedCombination (fun _ : Fin N => (1:ℤ)) u : ℤ):ℝ)=
        signedSubsetSum (fun _ : Fin N => (1:ℝ)) (signSetEquiv N u) := by
      unfold signedCombination signedSubsetSum
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      cases h : u i <;> simp [signSetEquiv,h]
    change u∈C ↔ signSetEquiv N u∈D
    simp only [C,D,mem_filter,mem_univ,true_and,←he,Int.cast_inj]
  have hs := normalized_card_signedSubsetSum_sq_le (fun _ : Fin N => (1:ℝ))
    univ (a:=(a:ℝ)) (d:=0) (le_refl 0) (fun _ _ => by norm_num)
  simp only [add_zero,Set.Icc_self,Set.mem_singleton_iff,card_univ,Fintype.card_fin] at hs
  change ((D.card:ℝ)/(2:ℝ)^N)^2≤_ at hs
  rw [←hcard] at hs
  change ((C.card:ℝ)/(2:ℝ)^N)^2≤1/(((N/2:ℕ):ℝ)+1) at hs
  have hN' : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hden : (N:ℝ)≤2*(((N/2:ℕ):ℝ)+1) := by
    exact_mod_cast (show N≤2*(N/2+1) by omega)
  have hbound : 1/(((N/2:ℕ):ℝ)+1)≤(2/Real.sqrt (N:ℝ))^2 := by
    rw [div_pow,Real.sq_sqrt hN'.le]
    apply (div_le_div_iff₀ (by positivity) hN').mpr
    nlinarith only [hden,Nat.cast_nonneg (N/2) (α:=ℝ)]
  nlinarith only [hs.trans hbound,show 0≤(C.card:ℝ)/(2:ℝ)^N by positivity,
    show 0≤2/Real.sqrt (N:ℝ) by positivity]

theorem signConstant_mod_fraction_le {N q : ℕ} (hN : 0<N) (hq : 0<q) (hsize : N≤4*q) :
    (signedCombinationZeroCount (fun _ : Fin N => (1:ZMod q)):ℝ)/(2:ℝ)^N ≤
      18/Real.sqrt (N:ℝ) := by
  classical
  let T := Icc (-4:ℤ) 4
  let S (u : Fin N → Bool) := signedCombination (fun _ : Fin N => (1:ℤ)) u
  let C := univ.filter (fun u : Fin N → Bool => signedCombination (fun _ => (1:ZMod q)) u=0)
  let D (k : ℤ) := univ.filter (fun u : Fin N → Bool => S u=(q:ℤ)*k)
  have hsub : C⊆T.biUnion D := by
    intro u hu
    have hc : ((S u:ℤ):ZMod q)=0 := by
      have hm : ((S u:ℤ):ZMod q)=signedCombination (fun _ => (1:ZMod q)) u := by
        unfold S signedCombination
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        cases u i <;> simp
      rw [hm]
      exact (mem_filter.mp hu).2
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (S u) q).mp hc
    have hlim : |S u|≤(N:ℤ) := by
      unfold S signedCombination
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
          _ = ∑ _i : Fin N, (1:ℤ) := by
            apply Finset.sum_congr rfl
            intro i _
            cases u i <;> simp
          _ ≤ (N:ℤ) := by simp
    rw [hk,abs_mul,abs_of_nonneg (by positivity : 0≤(q:ℤ))] at hlim
    have hQ : (0:ℤ)<q := by exact_mod_cast hq
    have hNQ : (N:ℤ)≤4*(q:ℤ) := by exact_mod_cast hsize
    have habs : |k|≤4 := by
      apply (mul_le_mul_iff_right₀ hQ).mp
      have h := hlim.trans hNQ
      simpa only [mul_comm] using h
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr (abs_le.mp habs),mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hsum (k : ℤ) : (D k).card/(2:ℝ)^N≤2/Real.sqrt (N:ℝ) :=
    signIntegerAtom_fraction_le hN _
  have hc : signedCombinationZeroCount (fun _ : Fin N => (1:ZMod q))=C.card := by
    unfold signedCombinationZeroCount
    congr 1
    ext u
    simp [C]
  rw [hc]
  calc
    _ ≤ ((T.biUnion D).card:ℝ)/(2:ℝ)^N := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
    _ ≤ (∑ k∈T, (D k).card:ℝ)/(2:ℝ)^N := div_le_div_of_nonneg_right
      (by exact_mod_cast card_biUnion_le) (by positivity)
    _ ≤ ∑ _k∈T, 2/Real.sqrt (N:ℝ) := by
      rw [sum_div]
      exact sum_le_sum fun k _ => hsum k
    _ = _ := by
      have ht : T.card=9 := by decide
      rw [sum_const, nsmul_eq_mul,ht]
      push_cast
      ring

end KacLimitSet2611
