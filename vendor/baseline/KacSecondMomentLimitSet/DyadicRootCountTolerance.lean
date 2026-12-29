import KacFiniteMomentLimitSet.DyadicBlockLifting

set_option autoImplicit false

open Filter KacFiniteMomentLimitSet
open scoped Topology

namespace KacSecondMomentLimitSet

theorem normalized_abs_of_dyadic_count_error {x : ℕ → ℝ} {c η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C)
    (hError : ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      |x n - c * dyadicLogScale b| ≤ η * dyadicLogScale b + C) :
    ∀ᶠ n : ℕ in atTop, |x n / Real.log (n : ℝ) - c| ≤ 2 * η := by
  apply eventually_of_dyadic_blocks
  filter_upwards [hError, dyadicLogScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop ((C + |c| * Real.log 2) / η))]
    with b hError hT hLarge
  intro n hn
  have hBounds := dyadicLogScale_degree_bounds hn
  have hLog : 0 < Real.log (n : ℝ) := hT.trans_le hBounds.1
  have hCost : C + |c| * Real.log 2 ≤ η * dyadicLogScale b := by
    have hh := (div_le_iff₀ hη).mp hLarge
    linarith only [hh]
  have hDelta : |Real.log (n : ℝ) - dyadicLogScale b| ≤ Real.log 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hBounds.1)]
    linarith only [hBounds.2]
  have hAbs : |x n - c * Real.log (n : ℝ)| ≤ 2 * η * dyadicLogScale b := by
    calc
      _ = |(x n - c * dyadicLogScale b) - c * (Real.log (n : ℝ) - dyadicLogScale b)| := by congr 1; ring
      _ ≤ |x n - c * dyadicLogScale b| + |c * (Real.log (n : ℝ) - dyadicLogScale b)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x n - c * dyadicLogScale b) (-(c * (Real.log (n : ℝ) - dyadicLogScale b)))
      _ ≤ (η * dyadicLogScale b + C) + |c| * Real.log 2 := by
        rw [abs_mul]
        exact add_le_add (hError n hn) (mul_le_mul_of_nonneg_left hDelta (abs_nonneg c))
      _ ≤ _ := by linarith only [hCost]
  rw [show x n / Real.log (n : ℝ) - c = (x n - c * Real.log (n : ℝ)) / Real.log (n : ℝ) by field_simp,
    abs_div, abs_of_pos hLog]
  apply (div_le_iff₀ hLog).mpr
  exact hAbs.trans (mul_le_mul_of_nonneg_left hBounds.1 (by positivity))

end KacSecondMomentLimitSet
