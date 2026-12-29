import KacLimitSet2611.AffineGridLagrangeDenominator

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem separated_node_distance_product_lower {d : ℕ} (z : Fin d → ℝ) {step : ℝ}
    (hstep : 0 ≤ step)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |z i - z j|) (i : Fin d) :
    step ^ (d - 1) * (i.val.factorial : ℝ) * ((d - 1 - i.val).factorial : ℝ) ≤
      ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, |z i - z j| := by
  calc
    _ = ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        |((0 : ℝ) + step * (i.val : ℝ)) - (0 + step * (j.val : ℝ))| :=
      (prod_affineGrid_erase_abs_sub_eq 0 step hstep i).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro j _
      rw [show (0 : ℝ) + step * (i.val : ℝ) - (0 + step * (j.val : ℝ)) =
        step * ((i.val : ℝ) - (j.val : ℝ)) by ring, abs_mul, abs_of_nonneg hstep]
      exact hSep i j

theorem separated_nodes_injective {d : ℕ} (z : Fin d → ℝ) {step : ℝ}
    (hstep : 0 < step)
    (hSep : ∀ i j, step * |(i.val : ℝ) - (j.val : ℝ)| ≤ |z i - z j|) :
    Function.Injective z := by
  intro i j hij
  have h := hSep i j
  rw [hij, sub_self, abs_zero] at h
  have hAbs : |(i.val : ℝ) - (j.val : ℝ)| = 0 := by nlinarith only [h, hstep, abs_nonneg ((i.val : ℝ) - (j.val : ℝ))]
  have hCast := sub_eq_zero.mp (abs_eq_zero.mp hAbs)
  exact Fin.ext (Nat.cast_injective hCast)

end KacFiniteMomentLimitSet
