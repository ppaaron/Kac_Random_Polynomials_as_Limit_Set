import KacFiniteMomentLimitSet.DyadicAnalyticScales
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem binary_log_tendsto : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) hn

theorem eventually_on_dyadic_blocks {Q : ℕ → Prop} (hQ : ∀ᶠ n : ℕ in atTop, Q n) :
    ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), Q n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hQ
  have hPow : Tendsto (fun b : ℕ => 2 ^ b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ))
  filter_upwards [hPow.eventually (eventually_ge_atTop N)] with b hb
  intro n hn
  exact hN n (hb.trans (Finset.mem_Ico.mp hn).1)

theorem eventually_of_dyadic_blocks {Q : ℕ → Prop}
    (hQ : ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), Q n) :
    ∀ᶠ n : ℕ in atTop, Q n := by
  filter_upwards [binary_log_tendsto.eventually hQ, eventually_ge_atTop (1 : ℕ)] with n hn hnOne
  apply hn n
  refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n
  simpa only [pow_succ, mul_comm] using h

theorem dyadicLogScale_degree_bounds {b n : ℕ}
    (hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b)) :
    dyadicLogScale b ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ dyadicLogScale b + Real.log 2 := by
  have hLo : ((2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hHi : (n : ℝ) ≤ 2 * ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
  have hNpos : 0 < (n : ℝ) := (by positivity : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ)).trans_le hLo
  refine ⟨Real.log_le_log (by positivity) hLo, ?_⟩
  have h := Real.log_le_log hNpos hHi
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at h
  dsimp only [dyadicLogScale]
  linarith only [h]

theorem dyadic_small_of_div_log_tendsto {x : ℕ → ℝ}
    (hx : Tendsto (fun n : ℕ => x n / Real.log (n : ℝ)) atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      x n ≤ ρ * dyadicLogScale b := by
  have hSmall : ∀ᶠ n : ℕ in atTop, x n ≤ (ρ / 2) * Real.log (n : ℝ) := by
    filter_upwards [hx.eventually (eventually_le_nhds (half_pos hρ)), eventually_ge_atTop (2 : ℕ)]
      with n hn hnTwo
    have hLog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (div_le_iff₀ hLog).mp hn
  filter_upwards [eventually_on_dyadic_blocks hSmall,
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop (Real.log 2))] with b hb hT
  intro n hn
  have hLog := (dyadicLogScale_degree_bounds hn).2
  have hMul := mul_le_mul_of_nonneg_left (show Real.log (n : ℝ) ≤ 2 * dyadicLogScale b by linarith only [hLog, hT])
    (half_pos hρ).le
  exact (hb n hn).trans (by nlinarith only [hMul])

theorem normalized_upper_of_dyadic_count_upper {x : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hUpper : ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
      x n ≤ c * dyadicLogScale b) :
    ∀ᶠ n : ℕ in atTop, x n / Real.log (n : ℝ) ≤ c := by
  have hAll : ∀ᶠ n : ℕ in atTop, x n ≤ c * Real.log (n : ℝ) := by
    apply eventually_of_dyadic_blocks
    filter_upwards [hUpper] with b hb
    intro n hn
    exact (hb n hn).trans (mul_le_mul_of_nonneg_left (dyadicLogScale_degree_bounds hn).1 hc)
  filter_upwards [hAll, eventually_ge_atTop (2 : ℕ)] with n hn hnTwo
  have hLog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact (div_le_iff₀ hLog).mpr hn

end KacFiniteMomentLimitSet
