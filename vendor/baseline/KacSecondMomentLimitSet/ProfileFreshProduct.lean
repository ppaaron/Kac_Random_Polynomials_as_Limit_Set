import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem fresh_profile_product_bound {ι : Type*} [DecidableEq ι] (S F : Finset ι) (hFS : F ⊆ S)
    (p : ι → ℝ) {pmin : ℝ} (hmin : 0 < pmin) (hp : ∀ i ∈ S, pmin ≤ p i) :
    (∏ i ∈ F, p i) ≤ (∏ i ∈ S, p i) / pmin ^ (S \ F).card := by
  have hNonneg (i : ι) (hi : i ∈ S) : 0 ≤ p i := hmin.le.trans (hp i hi)
  have hOmitted : pmin ^ (S \ F).card ≤ ∏ i ∈ S \ F, p i := by
    calc
      _ = ∏ _i ∈ S \ F, pmin := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hmin.le) (fun i hi => hp i (Finset.sdiff_subset hi))
  apply (le_div_iff₀ (pow_pos hmin _)).mpr
  have hh := mul_le_mul_of_nonneg_right hOmitted (Finset.prod_nonneg (fun i hi => hNonneg i (hFS hi)))
  have hEq : (∏ i ∈ S \ F, p i) * (∏ i ∈ F, p i) = ∏ i ∈ S, p i := Finset.prod_sdiff hFS
  nlinarith only [hh, hEq]

theorem joint_profile_probability_bound {ι : Type*} [DecidableEq ι] (S F : Finset ι) (hFS : F ⊆ S)
    (p : ι → ℝ) {pmin joint : ℝ} (hmin : 0 < pmin) (hp : ∀ i ∈ S, pmin ≤ p i)
    (hJoint : joint ≤ (∏ i ∈ S, p i) * (∏ i ∈ F, p i)) :
    joint ≤ (∏ i ∈ S, p i) ^ 2 / pmin ^ (S \ F).card := by
  have hProd : 0 ≤ ∏ i ∈ S, p i := Finset.prod_nonneg (fun i hi => hmin.le.trans (hp i hi))
  have hFresh := fresh_profile_product_bound S F hFS p hmin hp
  exact hJoint.trans ((mul_le_mul_of_nonneg_left hFresh hProd).trans_eq (by ring))

end KacSecondMomentLimitSet
