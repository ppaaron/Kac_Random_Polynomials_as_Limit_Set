import KacSecondMomentLimitSet.SecondMomentOutsideTubeTail
import KacSecondMomentLimitSet.TwoEdgeGeometricBudget
import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

open MeasureTheory Finset KacLimitSet2611 KacFiniteMomentLimitSet Set
open scoped BigOperators

namespace KacSecondMomentLimitSet

set_option maxHeartbeats 4000000 in
theorem second_moment_outside_core_family {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hM : FiniteSecondMoment ν) (hMean : (∫ x : ℝ, x ∂ν) = 0) (hSecond : (∫ x : ℝ, x^2 ∂ν) = 1)
    (J : Finset ℕ) (k S B : ℕ) (hJ : ∀ j ∈ J, j < 2^k ∨ 2^(k+S*B) ≤ j)
    (β : Bool → ℝ) (hβ : ∀ t, |β t| = 1) {R L ρ h : ℝ}
    (hBase : 2 ≤ ((1/2)*Real.log 2)*(k : ℝ)+R) (hR : 1/4 ≤ R) (hL : 0 ≤ L) (hρ : ρ ≤ 1/16)
    (hh : 0 < h) (hWidth : 2*R+L ≤ ((1/2)*Real.log 2)*(S : ℝ))
    (hStep : 1 ≤ ((1/2)*Real.log 2)*(S : ℝ)) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ (iidCoefficientMeasure ν).real E ≤
      640*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*Real.exp (-2*(R-1/4))/h^2 ∧
      ∀ ξ ∉ E, ∀ i : Fin B, ∀ t : Bool,
        ∀ z ∈ closedRealTube (((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R)
          (((1/2)*Real.log 2)*(k+S*i.val : ℕ)+R+L) ρ, ‖finiteIidKacField J (β t) ξ z‖ ≤ h := by
  let q : ℝ := (1/2)*Real.log 2
  let w : ℝ := q*(S : ℝ)
  let a (i : ℕ) : ℝ := q*(k+S*i : ℕ)+R
  let D (i : ℕ) : ℝ := R-1/4+w*(min i (B-1-i) : ℕ)
  have hQ : 0 < q := by dsimp only [q]; positivity
  have hW : 0 < w := zero_lt_one.trans_le hStep
  have hWOne : 1 ≤ w := hStep
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hm : 0 < (2 : ℕ)^k := pow_pos (by norm_num) k
  have hmM : (2 : ℕ)^k ≤ 2^(k+S*B) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hGeom (i : Fin B) : 2 ≤ a i.val ∧ 0 ≤ D i.val ∧
      (1/2)*Real.log ((2^k : ℕ) : ℝ)+D i.val+1/4 ≤ a i.val ∧
      a i.val+L ≤ (1/2)*Real.log ((2^(k+S*B) : ℕ) : ℝ)-D i.val-1/4 := by
    have hI : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hMin : (0 : ℝ) ≤ (min i.val (B-1-i.val) : ℕ) := Nat.cast_nonneg _
    have hMinI : ((min i.val (B-1-i.val) : ℕ) : ℝ) ≤ i.val := Nat.cast_le.mpr (min_le_left _ _)
    have hNat : i.val+min i.val (B-1-i.val)+1 ≤ B := by have hi := i.isLt; omega
    have hEnd : (i.val : ℝ)+(min i.val (B-1-i.val) : ℕ)+1 ≤ B := by exact_mod_cast hNat
    have hLeftMul := mul_le_mul_of_nonneg_left hMinI hW.le
    have hRightMul := mul_le_mul_of_nonneg_left hEnd hW.le
    have hNonneg := mul_nonneg hW.le hI
    have hMinNonneg := mul_nonneg hW.le hMin
    rw [dyadic_lag_log_center,dyadic_lag_log_center]
    dsimp only [a,D,w,q] at *
    push_cast at *
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hBase,hR,hWidth,hLeftMul,hRightMul,hNonneg,hMinNonneg]
  have hEach (i : Fin B) := second_moment_outside_tube_tail hM hMean hSecond J hJ hm hmM β hβ
    (hGeom i).1 (show a i.val ≤ a i.val+L by linarith) (hGeom i).2.1 hρ hh
    (hGeom i).2.2.1 (hGeom i).2.2.2
  choose E hE hProb hGood using hEach
  have hDecay : (∑ i : Fin B, Real.exp (-2*D i.val)) ≤ 4*Real.exp (-2*(R-1/4)) := by
    have hBudget := finite_two_edge_exponential_budget B (R := R-1/4) hW
    have hExp : Real.exp (-2*w) ≤ 1/2 := by
      rw [show -2*w = -(2*w) by ring,Real.exp_neg,←one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith only [Real.add_one_le_exp (2*w),hWOne])
    have hDen : 0 < 1-Real.exp (-2*w) := by linarith
    have hUpper : 2*Real.exp (-2*(R-1/4))/(1-Real.exp (-2*w)) ≤ 4*Real.exp (-2*(R-1/4)) := by
      apply (div_le_iff₀ hDen).mpr
      have hPos := Real.exp_pos (-2*(R-1/4))
      nlinarith
    have hSumEq : (∑ i : Fin B, Real.exp (-2*D i.val)) =
        ∑ i ∈ range B, Real.exp (-2*(R-1/4+w*(min i (B-1-i) : ℕ))) :=
      by simpa only [D] using Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (-2*D i)) B
    rw [hSumEq]
    exact hBudget.trans hUpper
  refine ⟨⋃ i : Fin B, E i,MeasurableSet.iUnion hE,?_,?_⟩
  · calc
      _ ≤ ∑ i : Fin B, (iidCoefficientMeasure ν).real (E i) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ i : Fin B, 160*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)*Real.exp (-2*D i.val)/h^2 := by
        apply sum_le_sum
        intro i hi
        simpa only [add_sub_cancel_left] using hProb i
      _ = (160*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)/h^2)*(∑ i : Fin B, Real.exp (-2*D i.val)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ (160*((⌈L/(1/16 : ℝ)⌉₊+1 : ℕ) : ℝ)/h^2)*(4*Real.exp (-2*(R-1/4))) :=
        mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = _ := by ring
  · intro ξ hξ i t z hz
    exact hGood i ξ (fun h => hξ (Set.mem_iUnion.mpr ⟨i,h⟩)) t z hz

end KacSecondMomentLimitSet
