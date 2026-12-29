import KacFiniteMomentLimitSet.CountPowerExponential

set_option autoImplicit false

open Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem small_powerset_card_bound {α : Type*} [DecidableEq α] (s : Finset α) (M : ℕ) :
    (s.powerset.filter (fun t => t.card ≤ M)).card ≤ (M + 1) * (s.card + 1) ^ M := by
  have hCover : s.powerset.filter (fun t => t.card ≤ M) ⊆
      (range (M + 1)).biUnion (fun j => powersetCard j s) := by
    intro t ht
    obtain ⟨htSub, htCard⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨t.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨mem_powerset.mp htSub, rfl⟩⟩
  calc
    _ ≤ ((range (M + 1)).biUnion (fun j => powersetCard j s)).card := card_le_card hCover
    _ ≤ ∑ j ∈ range (M + 1), (powersetCard j s).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (M + 1), (s.card + 1) ^ M := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      apply (Nat.choose_le_pow s.card j).trans
      have hjM : j ≤ M := Nat.le_of_lt_succ (mem_range.mp hj)
      exact (pow_le_pow_left₀ (Nat.zero_le _) (Nat.le_succ s.card) j).trans
        (pow_le_pow_right₀ (Nat.succ_le_succ (Nat.zero_le _)) hjM)
    _ = _ := by simp

theorem eventually_small_grid_entropy {κ C G η : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hC : 0 < C) (hG : 0 < G) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ N M : ℕ,
      (N : ℝ) ≤ G * (1 + T) → (M : ℝ) ≤ C * (1 + T ^ κ) →
      ((M + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) ^ M) ≤ Real.exp (η * T) := by
  let v : ℝ := (1 - κ) / 2
  have hv : 0 < v := by dsimp only [v]; linarith only [hκ₁]
  have hp : κ + v < 1 := by dsimp only [v]; linarith only [hκ₁]
  have hExp := eventually_stretched_exp_linear_lower hv (by norm_num : (0 : ℝ) < 1) (2 * G + 1)
  simp only [one_mul] at hExp
  have hPower := eventually_rpow_below_linear hp (half_pos hη) (2 * C)
  have hPrefactor := eventually_sublinear_count_power_budget hκ hκ₁
    (show 0 < C + 1 by linarith only [hC]) (by norm_num : (0 : ℝ) < 1) (half_pos hη)
  filter_upwards [hExp, hPower, hPrefactor, eventually_ge_atTop (1 : ℝ)] with T hExp hPower hPrefactor hT
  intro N M hN hM
  have hTPos : 0 < T := zero_lt_one.trans_le hT
  have hPowOne : 1 ≤ T ^ κ := Real.one_le_rpow hT hκ.le
  have hM' : (M : ℝ) ≤ 2 * C * T ^ κ := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hPowOne] : 1 + T ^ κ ≤ 2 * T ^ κ) hC.le
    nlinarith only [hM, h]
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ (2 * G + 1) * T := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hT] : 1 + T ≤ 2 * T) hG.le
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith only [hN, h, hT]
  have hBase : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hLog : Real.log ((N + 1 : ℕ) : ℝ) ≤ T ^ v :=
    (Real.log_le_iff_le_exp hBase).mpr (hN'.trans hExp)
  have hExponent : (M : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) ≤ (η / 2) * T := by
    calc
      _ ≤ (M : ℝ) * T ^ v := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)
      _ ≤ (2 * C * T ^ κ) * T ^ v := mul_le_mul_of_nonneg_right hM' (Real.rpow_nonneg hTPos.le _)
      _ = (2 * C) * T ^ (κ + v) := by rw [Real.rpow_add hTPos]; ring
      _ ≤ _ := hPower
  have hBasePower : ((N + 1 : ℕ) : ℝ) ^ M ≤ Real.exp ((η / 2) * T) := by
    calc
      _ = Real.exp ((M : ℝ) * Real.log ((N + 1 : ℕ) : ℝ)) := by rw [Real.exp_nat_mul, Real.exp_log hBase]
      _ ≤ _ := Real.exp_le_exp.mpr hExponent
  have hMOne : ((M + 1 : ℕ) : ℝ) ≤ (C + 1) * (1 + T ^ κ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith only [hM, Real.rpow_nonneg hTPos.le κ]
  have hPre := hPrefactor (M + 1) hMOne
  have hPrefinal : ((M + 1 : ℕ) : ℝ) ≤ Real.exp ((η / 2) * T) := by
    have hOne : 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
    have hPow : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (M + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hOne (Nat.succ_le_succ (Nat.zero_le M))
    exact hPow.trans (by simpa only [one_mul] using hPre)
  calc
    _ ≤ Real.exp ((η / 2) * T) * Real.exp ((η / 2) * T) :=
      mul_le_mul hPrefinal hBasePower (pow_nonneg hBase.le _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
