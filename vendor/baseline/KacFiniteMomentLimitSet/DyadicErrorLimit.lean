import KacFiniteMomentLimitSet.DyadicBlockLifting

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem degree_mem_binary_block {n : ℕ} (hn : 1 ≤ n) :
    n ∈ Finset.Ico (2 ^ Nat.log 2 n) (2 * 2 ^ Nat.log 2 n) := by
  refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n
  simpa only [pow_succ, mul_comm] using h

theorem normalized_dyadic_error_tendsto_zero (f : ℕ → ℕ → ℝ)
    (hSmall : ∀ ρ > 0, ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      |f b n| ≤ ρ * dyadicLogScale b) :
    Tendsto (fun n : ℕ => f (Nat.log 2 n) n / Real.log (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [binary_log_tendsto.eventually (hSmall (ε / 2) (half_pos hε)),
    eventually_ge_atTop (2 : ℕ)] with n hb hn
  have hMem := degree_mem_binary_block (show 1 ≤ n by omega)
  have hBound := hb n hMem
  have hLog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hLog]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (div_le_iff₀ hLog).mpr
  exact hBound.trans (mul_le_mul_of_nonneg_left (dyadicLogScale_degree_bounds hMem).1 (half_pos hε).le)

end KacFiniteMomentLimitSet
