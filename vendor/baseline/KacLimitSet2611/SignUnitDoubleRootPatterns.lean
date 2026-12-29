import KacLimitSet2611.LinearSignCharacterContraction
import KacLimitSet2611.ModularSignSumConcentration
import KacLimitSet2611.LittlewoodPolynomial
import Mathlib.Algebra.Polynomial.Derivative

/-! At the root 1, a square divisor forces both the value and the
derivative to vanish modulo an odd modulus comparable to the degree. -/
open Finset Polynomial Filter
open scoped Topology

namespace KacLimitSet2611

def linearSignModulus (N : ℕ) : ℕ := 2*(N/4)+1

noncomputable def signUnitDoubleRootPatterns (N : ℕ) : Finset (Fin N → Bool) := by
  classical
  let q := linearSignModulus N
  exact univ.filter (fun u => signedCombination
    (fun i : Fin N => ((1:ZMod q),(i.val:ZMod q))) u=0)

theorem card_signUnitDoubleRootPatterns_fraction_le {N : ℕ} (hN : 4≤N) :
    ((signUnitDoubleRootPatterns N).card:ℝ)/(2:ℝ)^N ≤
      72*((N:ℝ)^(-3/2:ℝ))+Real.exp (-(N:ℝ)/16) := by
  let q := linearSignModulus N
  have hq : 0<q := by dsimp [q,linearSignModulus]; omega
  letI : NeZero q := ⟨hq.ne'⟩
  have hsize : N≤4*q := by dsimp [q,linearSignModulus]; omega
  have hfit : q≤N := by dsimp [q,linearSignModulus]; omega
  have hodd : Odd q := by exact ⟨N/4,by unfold q linearSignModulus; omega⟩
  have h := signedCombinationPairZeroCount_fraction_le
    (fun _ : Fin N => (1:ZMod q)) (fun i => (i.val:ZMod q))
    (Real.exp_pos _).le (fun ψ χ hχ => norm_linearSignCharacter_prod_le hfit hodd ψ χ hχ)
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hNR : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have hszR : (N:ℝ)≤4*(q:ℝ) := by exact_mod_cast hsize
  rw [ZMod.card] at h
  change _ ≤ _ at h
  have hID : (signUnitDoubleRootPatterns N).card =
      signedCombinationZeroCount (fun i : Fin N => ((1:ZMod q),(i.val:ZMod q))) := by
    unfold signUnitDoubleRootPatterns signedCombinationZeroCount
    congr 1
    ext u
    simp
  rw [hID]
  apply h.trans
  apply add_le_add
  · calc
      _ ≤ (18/Real.sqrt (N:ℝ))/(q:ℝ) :=
        div_le_div_of_nonneg_right (signConstant_mod_fraction_le (by omega) hq hsize) hqR.le
      _ ≤ (18/Real.sqrt (N:ℝ))/((N:ℝ)/4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hszR])
      _ = _ := by
        rw [Real.sqrt_eq_rpow,show (-3/2:ℝ)= -(1/2+1) by norm_num,
          Real.rpow_neg hNR.le,Real.rpow_add hNR,Real.rpow_one]
        have hp : 0<(N:ℝ)^(1/2:ℝ) := Real.rpow_pos_of_pos hNR _
        field_simp
        ring
  · apply Real.exp_le_exp.mpr
    linarith only [hszR]

private theorem signPolynomialOfBool_eval_one_derivative
    {R : Type*} [CommRing R] {N : ℕ} (u : Fin N → Bool) :
    (signPolynomialOfBool R u).eval 1 =
      signedCombination (fun _ : Fin N => (1:R)) u ∧
    (signPolynomialOfBool R u).derivative.eval 1 =
      signedCombination (fun i : Fin N => (i.val:R)) u := by
  unfold signPolynomialOfBool signedCombination
  constructor
  · simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    apply sum_congr rfl
    intro i _
    cases u i <;> simp [signCoefficient]
  · simp only [derivative_sum,derivative_C_mul_X_pow,eval_finset_sum,eval_mul,eval_C,eval_pow,
      eval_X,one_pow,mul_one]
    apply sum_congr rfl
    intro i _
    cases u i <;> simp [signCoefficient]

theorem mem_signUnitDoubleRootPatterns_of_sq_dvd
    {N : ℕ} {u : Fin N → Bool} (h : (X-C (1:ℤ))^2∣signPolynomialOfBool ℤ u) :
    u∈signUnitDoubleRootPatterns N := by
  let q := linearSignModulus N
  have hM := map_dvd (Polynomial.mapRingHom (Int.castRingHom (ZMod q))) h
  change ((X-C (1:ℤ))^2).map (Int.castRingHom (ZMod q))∣
    (signPolynomialOfBool ℤ u).map (Int.castRingHom (ZMod q)) at hM
  simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,map_one,
    signPolynomialOfBool_map] at hM
  obtain ⟨f,hf⟩ := hM
  have hv : (signPolynomialOfBool (ZMod q) u).eval 1=0 := by
    rw [hf]
    simp [eval_mul]
  have hd : (signPolynomialOfBool (ZMod q) u).derivative.eval 1=0 := by
    rw [hf,pow_two]
    simp [derivative_mul,eval_add,eval_mul]
  obtain ⟨hv',hd'⟩ := signPolynomialOfBool_eval_one_derivative (R:=ZMod q) u
  unfold signUnitDoubleRootPatterns
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  apply Prod.ext
  · change (∑ i : Fin N, if u i then ((1:ZMod q),(i.val:ZMod q)) else -(1,(i.val:ZMod q))).1=0
    rw [show (∑ i : Fin N,
         if u i then ((1:ZMod q),(i.val:ZMod q)) else -(1,(i.val:ZMod q))).1 =
        signedCombination (fun _ : Fin N => (1:ZMod q)) u by
      change (AddMonoidHom.fst (ZMod q) (ZMod q)) (∑ i : Fin N,
        if u i then ((1:ZMod q),(i.val:ZMod q)) else -(1,(i.val:ZMod q)))=_
      rw [map_sum]
      unfold signedCombination
      apply sum_congr rfl
      intro i _
      cases u i <;> simp]
    exact hv'.symm.trans hv
  · change (∑ i : Fin N, if u i then ((1:ZMod q),(i.val:ZMod q)) else -(1,(i.val:ZMod q))).2=0
    rw [show (∑ i : Fin N,
         if u i then ((1:ZMod q),(i.val:ZMod q)) else -(1,(i.val:ZMod q))).2 =
        signedCombination (fun i : Fin N => (i.val:ZMod q)) u by
      change (AddMonoidHom.snd (ZMod q) (ZMod q)) (∑ i : Fin N,
        if u i then ((1:ZMod q),(i.val:ZMod q)) else -(1,(i.val:ZMod q)))=_
      rw [map_sum]
      unfold signedCombination
      apply sum_congr rfl
      intro i _
      cases u i <;> simp]
    exact hd'.symm.trans hd

end KacLimitSet2611
